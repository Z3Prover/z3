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
(declare-fun FStar.List.Tot.Base.splitAt (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.splitAt.fuel_instrumented (Fuel Universe Term Term Term) Term)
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
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.splitAt.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.splitAt.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.splitAt.fuel_instrumented))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.splitAt
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat) (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 (Prims.op_Equality Prims.int @x3 (BoxInt 0))))
       (ite
        (= @lb5 (BoxBool true))
        (FStar.Pervasives.Native.Mktuple2
         @u1
         @u1
         (Prims.list @u1 @x2)
         (Prims.list @u1 @x2)
         (Prims.Nil @u1 @x2)
         @x4)
        (let ((@lb6 @x4))
         (ite
          (is-Prims.Nil @lb6)
          (FStar.Pervasives.Native.Mktuple2
           @u1
           @u1
           (Prims.list @u1 @x2)
           (Prims.list @u1 @x2)
           (Prims.Nil @u1 @x2)
           @x4)
          (ite
           (is-Prims.Cons @lb6)
           (let
             ((@lb7
               (FStar.List.Tot.Base.splitAt.fuel_instrumented
                @u0
                @u1
                @x2
                (Prims.op_Subtraction @x3 (BoxInt 1))
                (Prims.Cons_@tl @lb6))))
            (FStar.Pervasives.Native.Mktuple2
             @u1
             @u1
             (Prims.list @u1 @x2)
             (Prims.list @u1 @x2)
             (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb6) (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
             (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))
           Tm_unit)))))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.splitAt.fuel_instrumented))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat) (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.splitAt.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.tuple2 @u1 @u1 (Prims.list @u1 @x2) (Prims.list @u1 @x2))))
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 (Prims.list @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1))))
    :pattern ((FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.splitAt))
  :named typing_FStar.List.Tot.Base.splitAt))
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
(declare-fun uu___747 () Universe)
; a : Type (Type)
(declare-fun x_5e83b7042f5739120e7ea31cbe8588ab_1 () Term)
; binder_x_5e83b7042f5739120e7ea31cbe8588ab_1
;;; Fact-ids: 
(assert
 (! (HasType x_5e83b7042f5739120e7ea31cbe8588ab_1 (Tm_type uu___747))
  :named binder_x_5e83b7042f5739120e7ea31cbe8588ab_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_da78f96abedc1324765319ec034a1f5e_3 () Term)
; binder_x_da78f96abedc1324765319ec034a1f5e_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_da78f96abedc1324765319ec034a1f5e_3
   (Prims.list uu___747 x_5e83b7042f5739120e7ea31cbe8588ab_1))
  :named binder_x_da78f96abedc1324765319ec034a1f5e_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.splitAt_length (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.splitAt_length@tok (Universe) Term)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (let l_1, l_2 = FStar.List.Tot.Base.splitAt n l in
;         (match FStar.List.Tot.Base.length l < n with
;           | true ->
;             FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;             FStar.List.Tot.Base.length l_2 == 0
;           | _ ->
;             FStar.List.Tot.Base.length l_1 == n /\
;             FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - n)
;         <:
;         Prims.prop) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (n = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(n = 0 = true) ==>
;         (forall (b: Prims.bool).
;             n = 0 == b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                 (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;                 (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;                 (~(Nil? l) ==>
;                   (forall (b: a) (b: Prims.list a).
;                       l == b :: b ==>
;                       n - 1 >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == n - 1 ==>
;                           n - 1 << n /\
;                           (forall (any_result: Prims.list a).
;                               b == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   (let l_1, l_2 = FStar.List.Tot.Base.splitAt (n - 1) b in
;                                     (match FStar.List.Tot.Base.length b < n - 1 with
;                                       | true ->
;                                         FStar.List.Tot.Base.length l_1 ==
;                                         FStar.List.Tot.Base.length b /\
;                                         FStar.List.Tot.Base.length l_2 == 0
;                                       | _ ->
;                                         FStar.List.Tot.Base.length l_1 == n - 1 /\
;                                         FStar.List.Tot.Base.length l_2 =
;                                         FStar.List.Tot.Base.length b - (n - 1))
;                                     <:
;                                     Prims.prop) ==>
;                                   k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec splitAt_length’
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
   ;; def=FStar.List.Pure.Properties.fst(38,2-42,38); use=FStar.List.Pure.Properties.fst(38,2-42,38)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(38,2-42,38)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           (let
             ((@lb2
               (FStar.List.Tot.Base.splitAt
                uu___747
                x_5e83b7042f5739120e7ea31cbe8588ab_1
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_da78f96abedc1324765319ec034a1f5e_3)))
            (let
              ((@lb3
                (Prims.op_LessThan
                 (FStar.List.Tot.Base.length
                  uu___747
                  x_5e83b7042f5739120e7ea31cbe8588ab_1
                  x_da78f96abedc1324765319ec034a1f5e_3)
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
             (ite
              (= @lb3 (BoxBool true))
              ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(38,2-42,38)
              (and
               ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(38,2-42,38)
               (or
                label_2
                ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                (=
                 (FStar.List.Tot.Base.length
                  uu___747
                  x_5e83b7042f5739120e7ea31cbe8588ab_1
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
                 (FStar.List.Tot.Base.length
                  uu___747
                  x_5e83b7042f5739120e7ea31cbe8588ab_1
                  x_da78f96abedc1324765319ec034a1f5e_3)))
               ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(38,2-42,38)
               (or
                label_3
                ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                (=
                 (FStar.List.Tot.Base.length
                  uu___747
                  x_5e83b7042f5739120e7ea31cbe8588ab_1
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))
                 (BoxInt 0))))
              ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(38,2-42,38)
              (and
               ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(38,2-42,38)
               (or
                label_4
                ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                (=
                 (FStar.List.Tot.Base.length
                  uu___747
                  x_5e83b7042f5739120e7ea31cbe8588ab_1
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
               ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(38,2-42,38)
               (or
                label_5
                ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                (=
                 (FStar.List.Tot.Base.length
                  uu___747
                  x_5e83b7042f5739120e7ea31cbe8588ab_1
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))
                 (Prims.op_Subtraction
                  (FStar.List.Tot.Base.length
                   uu___747
                   x_5e83b7042f5739120e7ea31cbe8588ab_1
                   x_da78f96abedc1324765319ec034a1f5e_3)
                  x_bb4e1c9af0265270f8e7a5f250f730e2_2))))))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(38,2-42,38)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(38,2-42,38)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(38,2-42,38)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(38,2-42,38)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(38,2-42,38)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(38,2-42,38)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(38,2-42,38)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(38,2-42,38)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(38,2-42,38)
         (and
          (implies
           ;; def=FStar.List.Pure.Properties.fst(38,5-38,10); use=FStar.List.Pure.Properties.fst(38,5-38,10)
           (=
            (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(38,2-42,38)
           (not
            ;; def=FStar.List.Pure.Properties.fst(38,5-38,10); use=FStar.List.Pure.Properties.fst(38,5-38,10)
            (=
             (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(38,2-42,38)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.List.Pure.Properties.fst(38,5-42,38); use=FStar.List.Pure.Properties.fst(38,5-42,38)
               (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)) @x2))
              ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(38,2-42,38)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                  (forall ((@x4 Term))
                   (! (implies
                     ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                     (Valid
                      ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                      (ApplyTT @x1 @x4))
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                      (ApplyTT @x3 @x4)))
                    :weight 0
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.7)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                 (and
                  (implies
                   ;; def=FStar.List.Pure.Properties.fst(27,3-27,4); use=FStar.List.Pure.Properties.fst(40,10-40,11)
                   (and
                    ;; def=FStar.List.Pure.Properties.fst(27,3-27,4); use=FStar.List.Pure.Properties.fst(40,10-40,11)
                    (not
                     ;; def=FStar.List.Pure.Properties.fst(27,3-27,4); use=FStar.List.Pure.Properties.fst(40,10-40,11)
                     (BoxBool_proj_0
                      (Prims.uu___is_Nil
                       uu___747
                       x_5e83b7042f5739120e7ea31cbe8588ab_1
                       x_da78f96abedc1324765319ec034a1f5e_3)))
                    ;; def=FStar.List.Pure.Properties.fst(27,3-27,4); use=FStar.List.Pure.Properties.fst(40,10-40,11)
                    (not
                     ;; def=FStar.List.Pure.Properties.fst(27,3-27,4); use=FStar.List.Pure.Properties.fst(40,10-40,11)
                     (BoxBool_proj_0
                      (Prims.uu___is_Cons
                       uu___747
                       x_5e83b7042f5739120e7ea31cbe8588ab_1
                       x_da78f96abedc1324765319ec034a1f5e_3))))
                   label_6)
                  (implies
                   ;; def=FStar.List.Pure.Properties.fst(27,3-41,8); use=FStar.List.Pure.Properties.fst(40,10-41,8)
                   (=
                    x_da78f96abedc1324765319ec034a1f5e_3
                    (Prims.Nil uu___747 x_5e83b7042f5739120e7ea31cbe8588ab_1))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 Prims.unit)
                      ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                       (ApplyTT @x3 @x4)))
                     :qid @query.8)))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                   (not
                    ;; def=FStar.List.Pure.Properties.fst(27,3-27,4); use=FStar.List.Pure.Properties.fst(40,10-40,11)
                    (BoxBool_proj_0
                     (Prims.uu___is_Nil
                      uu___747
                      x_5e83b7042f5739120e7ea31cbe8588ab_1
                      x_da78f96abedc1324765319ec034a1f5e_3)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 x_5e83b7042f5739120e7ea31cbe8588ab_1)
                      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___747 x_5e83b7042f5739120e7ea31cbe8588ab_1))
                          ;; def=FStar.List.Pure.Properties.fst(27,3-42,11); use=FStar.List.Pure.Properties.fst(40,10-42,11)
                          (=
                           x_da78f96abedc1324765319ec034a1f5e_3
                           (Prims.Cons uu___747 x_5e83b7042f5739120e7ea31cbe8588ab_1 @x4 @x5)))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(42,30-42,35)
                          (or
                           label_7
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(42,30-42,35)
                           (>=
                            (BoxInt_proj_0
                             (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                              (=
                               @x6
                               (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                             (and
                              ;; def=FStar.List.Pure.Properties.fst(38,2-42,38); use=FStar.List.Pure.Properties.fst(42,36-42,38)
                              (or
                               label_8
                               ;; def=FStar.List.Pure.Properties.fst(38,2-42,38); use=FStar.List.Pure.Properties.fst(42,36-42,38)
                               (Valid
                                ;; def=FStar.List.Pure.Properties.fst(38,2-42,38); use=FStar.List.Pure.Properties.fst(42,36-42,38)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 Prims.nat
                                 Prims.nat
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                  (BoxInt 1))
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.list uu___747 x_5e83b7042f5739120e7ea31cbe8588ab_1))
                                  ;; def=FStar.List.Pure.Properties.fst(27,3-42,11); use=FStar.List.Pure.Properties.fst(38,2-42,38)
                                  (= @x5 @x7))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     (let
                                       ((@lb9
                                         (FStar.List.Tot.Base.splitAt
                                          uu___747
                                          x_5e83b7042f5739120e7ea31cbe8588ab_1
                                          (Prims.op_Subtraction
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                           (BoxInt 1))
                                          @x5)))
                                      (let
                                        ((@lb10
                                          (Prims.op_LessThan
                                           (FStar.List.Tot.Base.length
                                            uu___747
                                            x_5e83b7042f5739120e7ea31cbe8588ab_1
                                            @x5)
                                           (Prims.op_Subtraction
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                            (BoxInt 1)))))
                                       (ite
                                        (= @lb10 (BoxBool true))
                                        ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                        (and
                                         ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                         (=
                                          (FStar.List.Tot.Base.length
                                           uu___747
                                           x_5e83b7042f5739120e7ea31cbe8588ab_1
                                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                          (FStar.List.Tot.Base.length
                                           uu___747
                                           x_5e83b7042f5739120e7ea31cbe8588ab_1
                                           @x5))
                                         ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                         (=
                                          (FStar.List.Tot.Base.length
                                           uu___747
                                           x_5e83b7042f5739120e7ea31cbe8588ab_1
                                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
                                          (BoxInt 0)))
                                        ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                        (and
                                         ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                         (=
                                          (FStar.List.Tot.Base.length
                                           uu___747
                                           x_5e83b7042f5739120e7ea31cbe8588ab_1
                                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                          (Prims.op_Subtraction
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                           (BoxInt 1)))
                                         ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                         (=
                                          (FStar.List.Tot.Base.length
                                           uu___747
                                           x_5e83b7042f5739120e7ea31cbe8588ab_1
                                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
                                          (Prims.op_Subtraction
                                           (FStar.List.Tot.Base.length
                                            uu___747
                                            x_5e83b7042f5739120e7ea31cbe8588ab_1
                                            @x5)
                                           (Prims.op_Subtraction
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                            (BoxInt 1)))))))))
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(42,15-42,29)
                                     (ApplyTT @x3 @x8)))
                                   :qid @query.13)))
                                :qid @query.12))))
                            :qid @query.11))))
                        :qid @query.10)))
                     :qid @query.9)))))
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

; QUERY ID: (FStar.List.Pure.Properties.splitAt_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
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
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___917 () Universe)
; a : Type (Type)
(declare-fun x_1a31d0715aa54453c49edd1fac6cd6be_1 () Term)
; binder_x_1a31d0715aa54453c49edd1fac6cd6be_1
;;; Fact-ids: 
(assert
 (! (HasType x_1a31d0715aa54453c49edd1fac6cd6be_1 (Tm_type uu___917))
  :named binder_x_1a31d0715aa54453c49edd1fac6cd6be_1))
; n1 : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; n2 : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_3 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_3 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3))
; l : Prims.list a (Prims.list a)
(declare-fun x_b0e3b4c4a8e38bd81ac31e7e23671017_4 () Term)
; binder_x_b0e3b4c4a8e38bd81ac31e7e23671017_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_b0e3b4c4a8e38bd81ac31e7e23671017_4
   (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
  :named binder_x_b0e3b4c4a8e38bd81ac31e7e23671017_4))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.splitAt_assoc (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.splitAt_assoc@tok (Universe) Term)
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
 (! ;; def=FStar.List.Pure.Properties.fst(48,20-48,24); use=FStar.List.Pure.Properties.fst(57,2-61,43)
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
; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list a & Prims.list a).
;       FStar.List.Tot.Base.splitAt n1 l == b ==>
;       (forall (b: Prims.list a) (b: Prims.list a).
;           b == (b, b) ==>
;           (forall (b: Prims.list a & Prims.list a).
;               FStar.List.Tot.Base.splitAt n2 b == b ==>
;               (forall (b: Prims.list a) (b: Prims.list a). b == (b, b) ==> n1 + n2 >= 0)))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (let l1, l2 = FStar.List.Tot.Base.splitAt n1 l in
;           (let l2, l3 = FStar.List.Tot.Base.splitAt n2 l2 in
;             (let l1', l2' = FStar.List.Tot.Base.splitAt (n1 + n2) l in
;               l1' == l1 @ l2 /\ l2' == l3)
;             <:
;             Prims.prop)
;           <:
;           Prims.prop) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (n1 = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(n1 = 0 = true) ==>
;           (forall (b: Prims.bool).
;               n1 = 0 == b ==>
;               (forall (k: Prims.pure_post Prims.unit).
;                   (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;                   (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;                   (~(Nil? l) ==>
;                     (forall (b: a) (b: Prims.list a).
;                         l == b :: b ==>
;                         n1 - 1 >= 0 /\
;                         (forall (return_val: Prims.nat).
;                             return_val == n1 - 1 ==>
;                             n1 - 1 << n1 /\
;                             (forall (any_result: Prims.list a).
;                                 b == any_result ==>
;                                 (forall (pure_result: Prims.unit).
;                                     (let l1, l2 = FStar.List.Tot.Base.splitAt (n1 - 1) b in
;                                       (let l2, l3 = FStar.List.Tot.Base.splitAt n2 l2 in
;                                         (let l1', l2' =
;                                             FStar.List.Tot.Base.splitAt (n1 - 1 + n2) b
;                                           in
;                                           l1' == l1 @ l2 /\ l2' == l3)
;                                         <:
;                                         Prims.prop)
;                                       <:
;                                       Prims.prop) ==>
;                                     k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec splitAt_assoc’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(57,2-61,43)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple2
             uu___917
             uu___917
             (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)
             (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)))
           ;; def=FStar.List.Pure.Properties.fst(50,10-50,31); use=FStar.List.Pure.Properties.fst(57,2-61,43)
           (=
            (FStar.List.Tot.Base.splitAt
             uu___917
             x_1a31d0715aa54453c49edd1fac6cd6be_1
             x_bb4e1c9af0265270f8e7a5f250f730e2_2
             x_b0e3b4c4a8e38bd81ac31e7e23671017_4)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
                 ;; def=FStar.List.Pure.Properties.fst(50,10-50,16); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                 (=
                  @x1
                  (FStar.Pervasives.Native.Mktuple2
                   uu___917
                   uu___917
                   (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)
                   (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)
                   @x2
                   @x3)))
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType
                     @x4
                     (FStar.Pervasives.Native.tuple2
                      uu___917
                      uu___917
                      (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)
                      (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)))
                    ;; def=FStar.List.Pure.Properties.fst(51,10-51,32); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                    (=
                     (FStar.List.Tot.Base.splitAt
                      uu___917
                      x_1a31d0715aa54453c49edd1fac6cd6be_1
                      x_bb4e1c9af0265270f8e7a5f250f730e2_3
                      @x3)
                     @x4))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType @x5 (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
                          ;; def=FStar.List.Pure.Properties.fst(51,10-51,16); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                          (=
                           @x4
                           (FStar.Pervasives.Native.Mktuple2
                            uu___917
                            uu___917
                            (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)
                            (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1)
                            @x5
                            @x6)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(52,29-52,36)
                         (or
                          label_1
                          ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                          (>=
                           (BoxInt_proj_0
                            (Prims.op_Addition
                             x_bb4e1c9af0265270f8e7a5f250f730e2_2
                             x_bb4e1c9af0265270f8e7a5f250f730e2_3))
                           (BoxInt_proj_0 (BoxInt 0)))))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(57,2-61,43)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(57,2-61,43)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.splitAt
                 uu___917
                 x_1a31d0715aa54453c49edd1fac6cd6be_1
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_b0e3b4c4a8e38bd81ac31e7e23671017_4)))
             (let
               ((@lb3
                 (FStar.List.Tot.Base.splitAt
                  uu___917
                  x_1a31d0715aa54453c49edd1fac6cd6be_1
                  x_bb4e1c9af0265270f8e7a5f250f730e2_3
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))))
              (let
                ((@lb4
                  (FStar.List.Tot.Base.splitAt
                   uu___917
                   x_1a31d0715aa54453c49edd1fac6cd6be_1
                   (Prims.op_Addition
                    x_bb4e1c9af0265270f8e7a5f250f730e2_2
                    x_bb4e1c9af0265270f8e7a5f250f730e2_3)
                   x_b0e3b4c4a8e38bd81ac31e7e23671017_4)))
               ;; def=FStar.List.Pure.Properties.fst(53,6-53,34); use=FStar.List.Pure.Properties.fst(57,2-61,43)
               (and
                ;; def=FStar.List.Pure.Properties.fst(53,6-53,21); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                (or
                 label_3
                 ;; def=FStar.List.Pure.Properties.fst(53,6-53,21); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                 (=
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
                  (FStar.List.Tot.Base.op_At
                   uu___917
                   x_1a31d0715aa54453c49edd1fac6cd6be_1
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb2)
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))))
                ;; def=FStar.List.Pure.Properties.fst(53,25-53,34); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                (or
                 label_4
                 ;; def=FStar.List.Pure.Properties.fst(53,25-53,34); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                 (=
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(57,2-61,43)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(57,2-61,43)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(57,2-61,43)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(57,2-61,43)
             (ApplyTT @x0 @x1)))
          :qid @query.8)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(57,2-61,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(57,2-61,43)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(57,2-61,43)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(57,2-61,43)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.10)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(57,2-61,43)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(57,5-57,11); use=FStar.List.Pure.Properties.fst(57,5-57,11)
            (=
             (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
             (BoxBool true))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                (ApplyTT @x1 @x2)))
              :qid @query.11)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(57,2-61,43)
            (not
             ;; def=FStar.List.Pure.Properties.fst(57,5-57,11); use=FStar.List.Pure.Properties.fst(57,5-57,11)
             (=
              (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
              (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.bool)
                ;; def=FStar.List.Pure.Properties.fst(57,5-61,43); use=FStar.List.Pure.Properties.fst(57,5-61,43)
                (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)) @x2))
               ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(57,2-61,43)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                   (forall ((@x4 Term))
                    (! (implies
                      ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                      (Valid
                       ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                       (ApplyTT @x1 @x4))
                      ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                       (ApplyTT @x3 @x4)))
                     :weight 0
                     :pattern ((ApplyTT @x3 @x4))
                     :qid @query.14)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                  (and
                   (implies
                    ;; def=FStar.List.Pure.Properties.fst(47,3-47,4); use=FStar.List.Pure.Properties.fst(59,10-59,11)
                    (and
                     ;; def=FStar.List.Pure.Properties.fst(47,3-47,4); use=FStar.List.Pure.Properties.fst(59,10-59,11)
                     (not
                      ;; def=FStar.List.Pure.Properties.fst(47,3-47,4); use=FStar.List.Pure.Properties.fst(59,10-59,11)
                      (BoxBool_proj_0
                       (Prims.uu___is_Nil
                        uu___917
                        x_1a31d0715aa54453c49edd1fac6cd6be_1
                        x_b0e3b4c4a8e38bd81ac31e7e23671017_4)))
                     ;; def=FStar.List.Pure.Properties.fst(47,3-47,4); use=FStar.List.Pure.Properties.fst(59,10-59,11)
                     (not
                      ;; def=FStar.List.Pure.Properties.fst(47,3-47,4); use=FStar.List.Pure.Properties.fst(59,10-59,11)
                      (BoxBool_proj_0
                       (Prims.uu___is_Cons
                        uu___917
                        x_1a31d0715aa54453c49edd1fac6cd6be_1
                        x_b0e3b4c4a8e38bd81ac31e7e23671017_4))))
                    label_5)
                   (implies
                    ;; def=FStar.List.Pure.Properties.fst(47,3-60,8); use=FStar.List.Pure.Properties.fst(59,10-60,8)
                    (=
                     x_b0e3b4c4a8e38bd81ac31e7e23671017_4
                     (Prims.Nil uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                        (ApplyTT @x3 @x4)))
                      :qid @query.15)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                    (not
                     ;; def=FStar.List.Pure.Properties.fst(47,3-47,4); use=FStar.List.Pure.Properties.fst(59,10-59,11)
                     (BoxBool_proj_0
                      (Prims.uu___is_Nil
                       uu___917
                       x_1a31d0715aa54453c49edd1fac6cd6be_1
                       x_b0e3b4c4a8e38bd81ac31e7e23671017_4)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 x_1a31d0715aa54453c49edd1fac6cd6be_1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
                           ;; def=FStar.List.Pure.Properties.fst(47,3-61,13); use=FStar.List.Pure.Properties.fst(59,10-61,13)
                           (=
                            x_b0e3b4c4a8e38bd81ac31e7e23671017_4
                            (Prims.Cons uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1 @x4 @x5)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(61,31-61,37)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(61,31-61,37)
                            (>=
                             (BoxInt_proj_0
                              (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                             (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.nat)
                               ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                               (=
                                @x6
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                 (BoxInt 1))))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                              (and
                               ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(61,41-61,43)
                               (or
                                label_7
                                ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(61,41-61,43)
                                (Valid
                                 ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(61,41-61,43)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  Prims.nat
                                  Prims.nat
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                   (BoxInt 1))
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (Prims.list uu___917 x_1a31d0715aa54453c49edd1fac6cd6be_1))
                                   ;; def=FStar.List.Pure.Properties.fst(47,3-61,13); use=FStar.List.Pure.Properties.fst(57,2-61,43)
                                   (= @x5 @x7))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(61,17-61,30)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 Prims.unit)
                                      (let
                                        ((@lb9
                                          (FStar.List.Tot.Base.splitAt
                                           uu___917
                                           x_1a31d0715aa54453c49edd1fac6cd6be_1
                                           (Prims.op_Subtraction
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                            (BoxInt 1))
                                           @x5)))
                                       (let
                                         ((@lb10
                                           (FStar.List.Tot.Base.splitAt
                                            uu___917
                                            x_1a31d0715aa54453c49edd1fac6cd6be_1
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_3
                                            (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))))
                                        (let
                                          ((@lb11
                                            (FStar.List.Tot.Base.splitAt
                                             uu___917
                                             x_1a31d0715aa54453c49edd1fac6cd6be_1
                                             (Prims.op_Addition
                                              (Prims.op_Subtraction
                                               x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                               (BoxInt 1))
                                              x_bb4e1c9af0265270f8e7a5f250f730e2_3)
                                             @x5)))
                                         ;; def=FStar.List.Pure.Properties.fst(53,6-53,34); use=FStar.List.Pure.Properties.fst(61,17-61,30)
                                         (and
                                          ;; def=FStar.List.Pure.Properties.fst(53,6-53,21); use=FStar.List.Pure.Properties.fst(61,17-61,30)
                                          (=
                                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb11)
                                           (FStar.List.Tot.Base.op_At
                                            uu___917
                                            x_1a31d0715aa54453c49edd1fac6cd6be_1
                                            (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
                                            (FStar.Pervasives.Native.Mktuple2_@_1 @lb10)))
                                          ;; def=FStar.List.Pure.Properties.fst(53,25-53,34); use=FStar.List.Pure.Properties.fst(61,17-61,30)
                                          (=
                                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb11)
                                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb10)))))))
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(61,17-61,30)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(61,17-61,30)
                                      (ApplyTT @x3 @x8)))
                                    :qid @query.20)))
                                 :qid @query.19))))
                             :qid @query.18))))
                         :qid @query.17)))
                      :qid @query.16)))))
                 :qid @query.13)))
              :qid @query.12)))))
         :qid @query.9)))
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

; QUERY ID: (FStar.List.Pure.Properties.splitAt_assoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___917 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(47,3-61,43); use=FStar.List.Pure.Properties.fst(47,3-61,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5))
  :named refinement_kinding_Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(47,3-61,43); use=FStar.List.Pure.Properties.fst(47,3-61,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x5))
      ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(57,2-61,43)
      ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(57,2-61,43)
      (Valid
       ;; def=FStar.List.Pure.Properties.fst(57,2-61,43); use=FStar.List.Pure.Properties.fst(57,2-61,43)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5))
  :named refinement_interpretation_Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5))
; haseq for Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(47,3-61,43); use=FStar.List.Pure.Properties.fst(47,3-61,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5))
  :named haseqTm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(48,20-48,24); use=FStar.List.Pure.Properties.fst(48,4-48,9)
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
;   (n1: Prims.nat)
;   (n2: Prims.nat)
;   (l: Prims.list a)
;   (a: Type)
;   (n1: Prims.nat)
;   (n2: Prims.nat)
;   (l: Prims.list a {n1 << n1})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list a & Prims.list a).
;     FStar.List.Tot.Base.splitAt n1 l == b ==>
;     (forall (b: Prims.list a) (b: Prims.list a).
;         b == (b, b) ==>
;         (forall (b: Prims.list a & Prims.list a).
;             FStar.List.Tot.Base.splitAt n2 b == b ==>
;             (forall (b: Prims.list a) (b: Prims.list a). b == (b, b) ==> n1 + n2 >= 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec splitAt_assoc’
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
   ;; def=FStar.List.Pure.Properties.fst(44,0-61,43); use=FStar.List.Pure.Properties.fst(44,0-61,43)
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
       (HasType @x0 (Tm_type uu___917))
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 (Prims.list uu___917 @x0))
       (HasType @x4 (Tm_type uu___917))
       (HasType @x5 Prims.nat)
       (HasType @x6 Prims.nat)
       (HasType @x7 (Tm_refine_ed5ebc1fc6bfc26595fd46c77b15a5e5 uu___917 @x5 @x1 @x4))
       (HasType @x8 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(49,18-53,34)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType
           @x9
           (FStar.Pervasives.Native.tuple2
            uu___917
            uu___917
            (Prims.list uu___917 @x4)
            (Prims.list uu___917 @x4)))
          ;; def=FStar.List.Pure.Properties.fst(50,10-50,31); use=FStar.List.Pure.Properties.fst(50,10-50,31)
          (= (FStar.List.Tot.Base.splitAt uu___917 @x4 @x5 @x7) @x9))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(49,18-53,34)
         (forall ((@x10 Term))
          (! (implies
            (HasType @x10 (Prims.list uu___917 @x4))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(49,18-53,34)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 (Prims.list uu___917 @x4))
                ;; def=FStar.List.Pure.Properties.fst(50,10-50,16); use=FStar.List.Pure.Properties.fst(50,10-50,16)
                (=
                 @x9
                 (FStar.Pervasives.Native.Mktuple2
                  uu___917
                  uu___917
                  (Prims.list uu___917 @x4)
                  (Prims.list uu___917 @x4)
                  @x10
                  @x11)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(49,18-53,34)
               (forall ((@x12 Term))
                (! (implies
                  (and
                   (HasType
                    @x12
                    (FStar.Pervasives.Native.tuple2
                     uu___917
                     uu___917
                     (Prims.list uu___917 @x4)
                     (Prims.list uu___917 @x4)))
                   ;; def=FStar.List.Pure.Properties.fst(51,10-51,32); use=FStar.List.Pure.Properties.fst(51,10-51,32)
                   (= (FStar.List.Tot.Base.splitAt uu___917 @x4 @x6 @x11) @x12))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(49,18-53,34)
                  (forall ((@x13 Term))
                   (! (implies
                     (HasType @x13 (Prims.list uu___917 @x4))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(49,18-53,34)
                     (forall ((@x14 Term))
                      (! (implies
                        (and
                         (HasType @x14 (Prims.list uu___917 @x4))
                         ;; def=FStar.List.Pure.Properties.fst(51,10-51,16); use=FStar.List.Pure.Properties.fst(51,10-51,16)
                         (=
                          @x12
                          (FStar.Pervasives.Native.Mktuple2
                           uu___917
                           uu___917
                           (Prims.list uu___917 @x4)
                           (Prims.list uu___917 @x4)
                           @x13
                           @x14)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(52,29-52,36)
                        (or
                         label_1
                         ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(52,29-52,36)
                         (>= (BoxInt_proj_0 (Prims.op_Addition @x5 @x6)) (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.splitAt_assoc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___303 () Universe)
; a : Type (Type)
(declare-fun x_db06958f70e861803ee334dc1c6f0192_1 () Term)
; binder_x_db06958f70e861803ee334dc1c6f0192_1
;;; Fact-ids: 
(assert
 (! (HasType x_db06958f70e861803ee334dc1c6f0192_1 (Tm_type uu___303))
  :named binder_x_db06958f70e861803ee334dc1c6f0192_1))
; l : Prims.list a (Prims.list a)
(declare-fun x_ff281d109f5d251108a9bbdafd4ea679_2 () Term)
; binder_x_ff281d109f5d251108a9bbdafd4ea679_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_ff281d109f5d251108a9bbdafd4ea679_2
   (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1))
  :named binder_x_ff281d109f5d251108a9bbdafd4ea679_2))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.splitAt_length_total (Universe Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.splitAt_length_total@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length l) l == (l, []) ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             b << l /\
;             (forall (any_result: Prims.list a).
;                 b == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length b) b == (b, []) ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec splitAt_length_total’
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
   ;; def=FStar.List.Pure.Properties.fst(67,2-69,38); use=FStar.List.Pure.Properties.fst(67,2-69,38)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(67,2-69,38)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Pure.Properties.fst(65,35-65,68); use=FStar.List.Pure.Properties.fst(67,2-69,38)
           (or
            label_2
            ;; def=FStar.List.Pure.Properties.fst(65,35-65,68); use=FStar.List.Pure.Properties.fst(67,2-69,38)
            (=
             (FStar.List.Tot.Base.splitAt
              uu___303
              x_db06958f70e861803ee334dc1c6f0192_1
              (FStar.List.Tot.Base.length
               uu___303
               x_db06958f70e861803ee334dc1c6f0192_1
               x_ff281d109f5d251108a9bbdafd4ea679_2)
              x_ff281d109f5d251108a9bbdafd4ea679_2)
             (FStar.Pervasives.Native.Mktuple2
              uu___303
              uu___303
              (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1)
              (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1)
              x_ff281d109f5d251108a9bbdafd4ea679_2
              (Prims.Nil uu___303 x_db06958f70e861803ee334dc1c6f0192_1)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(67,2-69,38)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(67,2-69,38)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(67,2-69,38)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(67,2-69,38)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(67,2-69,38)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(67,2-69,38)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(67,2-69,38)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(67,2-69,38)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(67,2-69,38)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(67,2-69,38)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(67,2-69,38)
         (and
          (implies
           ;; def=FStar.List.Pure.Properties.fst(64,40-64,41); use=FStar.List.Pure.Properties.fst(67,8-67,9)
           (and
            ;; def=FStar.List.Pure.Properties.fst(64,40-64,41); use=FStar.List.Pure.Properties.fst(67,8-67,9)
            (not
             ;; def=FStar.List.Pure.Properties.fst(64,40-64,41); use=FStar.List.Pure.Properties.fst(67,8-67,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___303
               x_db06958f70e861803ee334dc1c6f0192_1
               x_ff281d109f5d251108a9bbdafd4ea679_2)))
            ;; def=FStar.List.Pure.Properties.fst(64,40-64,41); use=FStar.List.Pure.Properties.fst(67,8-67,9)
            (not
             ;; def=FStar.List.Pure.Properties.fst(64,40-64,41); use=FStar.List.Pure.Properties.fst(67,8-67,9)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___303
               x_db06958f70e861803ee334dc1c6f0192_1
               x_ff281d109f5d251108a9bbdafd4ea679_2))))
           label_3)
          (implies
           ;; def=FStar.List.Pure.Properties.fst(64,40-68,6); use=FStar.List.Pure.Properties.fst(67,8-68,6)
           (=
            x_ff281d109f5d251108a9bbdafd4ea679_2
            (Prims.Nil uu___303 x_db06958f70e861803ee334dc1c6f0192_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(67,2-69,38)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(67,2-69,38)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(67,2-69,38)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(67,2-69,38)
           (not
            ;; def=FStar.List.Pure.Properties.fst(64,40-64,41); use=FStar.List.Pure.Properties.fst(67,8-67,9)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___303
              x_db06958f70e861803ee334dc1c6f0192_1
              x_ff281d109f5d251108a9bbdafd4ea679_2)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(67,2-69,38)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_db06958f70e861803ee334dc1c6f0192_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(67,2-69,38)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1))
                  ;; def=FStar.List.Pure.Properties.fst(64,40-69,11); use=FStar.List.Pure.Properties.fst(67,8-69,11)
                  (=
                   x_ff281d109f5d251108a9bbdafd4ea679_2
                   (Prims.Cons uu___303 x_db06958f70e861803ee334dc1c6f0192_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(67,2-69,38)
                 (and
                  ;; def=FStar.List.Pure.Properties.fst(67,2-69,38); use=FStar.List.Pure.Properties.fst(69,36-69,38)
                  (or
                   label_4
                   ;; def=FStar.List.Pure.Properties.fst(67,2-69,38); use=FStar.List.Pure.Properties.fst(69,36-69,38)
                   (Valid
                    ;; def=FStar.List.Pure.Properties.fst(67,2-69,38); use=FStar.List.Pure.Properties.fst(69,36-69,38)
                    (Prims.precedes
                     uu___303
                     uu___303
                     (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1)
                     (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1)
                     @x3
                     x_ff281d109f5d251108a9bbdafd4ea679_2)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(67,2-69,38)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1))
                      ;; def=FStar.List.Pure.Properties.fst(64,40-69,11); use=FStar.List.Pure.Properties.fst(67,2-69,38)
                      (= @x3 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(69,15-69,35)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.List.Pure.Properties.fst(65,35-65,68); use=FStar.List.Pure.Properties.fst(69,15-69,35)
                         (=
                          (FStar.List.Tot.Base.splitAt
                           uu___303
                           x_db06958f70e861803ee334dc1c6f0192_1
                           (FStar.List.Tot.Base.length
                            uu___303
                            x_db06958f70e861803ee334dc1c6f0192_1
                            @x3)
                           @x3)
                          (FStar.Pervasives.Native.Mktuple2
                           uu___303
                           uu___303
                           (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1)
                           (Prims.list uu___303 x_db06958f70e861803ee334dc1c6f0192_1)
                           @x3
                           (Prims.Nil uu___303 x_db06958f70e861803ee334dc1c6f0192_1))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(69,15-69,35)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(69,15-69,35)
                         (ApplyTT @x1 @x5)))
                       :qid @query.8)))
                    :qid @query.7))))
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

; QUERY ID: (FStar.List.Pure.Properties.splitAt_length_total, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
; universe local constant
(declare-fun uu___604 () Universe)
; a : Type (Type)
(declare-fun x_cba92c9e7ed98e05ba288af655e27ea0_1 () Term)
; binder_x_cba92c9e7ed98e05ba288af655e27ea0_1
;;; Fact-ids: 
(assert
 (! (HasType x_cba92c9e7ed98e05ba288af655e27ea0_1 (Tm_type uu___604))
  :named binder_x_cba92c9e7ed98e05ba288af655e27ea0_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_22074c7c50273f48fda47dc980ee9e51_3 () Term)
; binder_x_22074c7c50273f48fda47dc980ee9e51_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_22074c7c50273f48fda47dc980ee9e51_3
   (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1))
  :named binder_x_22074c7c50273f48fda47dc980ee9e51_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_append (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_append@tok (Universe) Term)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (_: Prims.squash (n <= FStar.List.Tot.Base.length l)).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list a & Prims.list a).
;       FStar.List.Tot.Base.splitAt n l == b ==>
;       (forall (b: Prims.list a) (b: Prims.list a).
;           b == (b, b) ==> b @ b == l ==> Prims.hasEq Prims.nat)) /\
; (forall (p: Prims.pure_post Prims.unit).
;     n <= FStar.List.Tot.Base.length l /\
;     (forall (pure_result: Prims.unit).
;         (let l1, l2 = FStar.List.Tot.Base.splitAt n l in
;           l1 @ l2 == l /\ FStar.List.Tot.Base.length l1 = n) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (n == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(n = 0) ==>
;           (forall (b: Prims.int).
;               n == b ==>
;               (forall (k: Prims.pure_post Prims.unit).
;                   (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;                   (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;                   (~(Nil? l) ==>
;                     (forall (b: a) (b: Prims.list a).
;                         l == b :: b ==>
;                         n - 1 >= 0 /\
;                         (forall (return_val: Prims.nat).
;                             return_val == n - 1 ==>
;                             (n - 1 << n \/ n - 1 === n /\ b << l) /\
;                             (forall (any_result: Prims.list a).
;                                 b == any_result ==>
;                                 n - 1 <= FStar.List.Tot.Base.length b /\
;                                 (forall (pure_result: Prims.unit).
;                                     (let l1, l2 = FStar.List.Tot.Base.splitAt (n - 1) b in
;                                       l1 @ l2 == b /\ FStar.List.Tot.Base.length l1 = n - 1) ==>
;                                     k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_append’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(79,2-84,46)
    (forall ((@x0 Term))
     (! (implies
       (HasType
        @x0
        (Prims.squash
         (Prims.b2t
          (Prims.op_LessThanOrEqual
           x_bb4e1c9af0265270f8e7a5f250f730e2_2
           (FStar.List.Tot.Base.length
            uu___604
            x_cba92c9e7ed98e05ba288af655e27ea0_1
            x_22074c7c50273f48fda47dc980ee9e51_3)))))
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(79,2-84,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple2
             uu___604
             uu___604
             (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1)
             (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1)))
           ;; def=FStar.List.Pure.Properties.fst(77,18-77,38); use=FStar.List.Pure.Properties.fst(79,2-84,46)
           (=
            (FStar.List.Tot.Base.splitAt
             uu___604
             x_cba92c9e7ed98e05ba288af655e27ea0_1
             x_bb4e1c9af0265270f8e7a5f250f730e2_2
             x_22074c7c50273f48fda47dc980ee9e51_3)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(79,2-84,46)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(79,2-84,46)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1))
                 ;; def=FStar.List.Pure.Properties.fst(77,18-77,24); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                 (=
                  @x1
                  (FStar.Pervasives.Native.Mktuple2
                   uu___604
                   uu___604
                   (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1)
                   (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1)
                   @x2
                   @x3))
                 ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                 (=
                  (FStar.List.Tot.Base.append uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1 @x2 @x3)
                  x_22074c7c50273f48fda47dc980ee9e51_3))
                ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(74,40-74,41)
                (or
                 label_1
                 ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                  (Prims.hasEq U_zero Prims.nat))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(79,2-84,46)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(79,2-84,46)
        (<=
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___604
           x_cba92c9e7ed98e05ba288af655e27ea0_1
           x_22074c7c50273f48fda47dc980ee9e51_3)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(79,2-84,46)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.splitAt
                 uu___604
                 x_cba92c9e7ed98e05ba288af655e27ea0_1
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_22074c7c50273f48fda47dc980ee9e51_3)))
             ;; def=FStar.List.Pure.Properties.fst(78,14-78,48); use=FStar.List.Pure.Properties.fst(79,2-84,46)
             (and
              ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(79,2-84,46)
              (or
               label_3
               ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(79,2-84,46)
               (=
                (FStar.List.Tot.Base.append
                 uu___604
                 x_cba92c9e7ed98e05ba288af655e27ea0_1
                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2)
                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))
                x_22074c7c50273f48fda47dc980ee9e51_3))
              ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(79,2-84,46)
              (or
               label_4
               ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(79,2-84,46)
               (=
                (FStar.List.Tot.Base.length
                 uu___604
                 x_cba92c9e7ed98e05ba288af655e27ea0_1
                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
                x_bb4e1c9af0265270f8e7a5f250f730e2_2)))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(79,2-84,46)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(79,2-84,46)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(79,2-84,46)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(79,2-84,46)
             (ApplyTT @x0 @x1)))
          :qid @query.5)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(79,2-84,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(79,2-84,46)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(79,2-84,46)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(79,2-84,46)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.7)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(79,2-84,46)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(74,40-80,5); use=FStar.List.Pure.Properties.fst(79,8-80,5)
            (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                (ApplyTT @x1 @x2)))
              :qid @query.8)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(79,2-84,46)
            (not
             ;; def=FStar.List.Pure.Properties.fst(74,40-80,5); use=FStar.List.Pure.Properties.fst(79,8-80,5)
             (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(79,2-84,46)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.int)
                ;; def=FStar.List.Pure.Properties.fst(74,40-81,5); use=FStar.List.Pure.Properties.fst(79,8-81,5)
                (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 @x2))
               ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(79,2-84,46)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                   (forall ((@x4 Term))
                    (! (implies
                      ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                      (Valid
                       ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                       (ApplyTT @x1 @x4))
                      ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                       (ApplyTT @x3 @x4)))
                     :weight 0
                     :pattern ((ApplyTT @x3 @x4))
                     :qid @query.11)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                  (and
                   (implies
                    ;; def=FStar.List.Pure.Properties.fst(74,48-74,49); use=FStar.List.Pure.Properties.fst(82,10-82,11)
                    (and
                     ;; def=FStar.List.Pure.Properties.fst(74,48-74,49); use=FStar.List.Pure.Properties.fst(82,10-82,11)
                     (not
                      ;; def=FStar.List.Pure.Properties.fst(74,48-74,49); use=FStar.List.Pure.Properties.fst(82,10-82,11)
                      (BoxBool_proj_0
                       (Prims.uu___is_Nil
                        uu___604
                        x_cba92c9e7ed98e05ba288af655e27ea0_1
                        x_22074c7c50273f48fda47dc980ee9e51_3)))
                     ;; def=FStar.List.Pure.Properties.fst(74,48-74,49); use=FStar.List.Pure.Properties.fst(82,10-82,11)
                     (not
                      ;; def=FStar.List.Pure.Properties.fst(74,48-74,49); use=FStar.List.Pure.Properties.fst(82,10-82,11)
                      (BoxBool_proj_0
                       (Prims.uu___is_Cons
                        uu___604
                        x_cba92c9e7ed98e05ba288af655e27ea0_1
                        x_22074c7c50273f48fda47dc980ee9e51_3))))
                    label_5)
                   (implies
                    ;; def=FStar.List.Pure.Properties.fst(74,48-83,8); use=FStar.List.Pure.Properties.fst(82,10-83,8)
                    (=
                     x_22074c7c50273f48fda47dc980ee9e51_3
                     (Prims.Nil uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                        (ApplyTT @x3 @x4)))
                      :qid @query.12)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                    (not
                     ;; def=FStar.List.Pure.Properties.fst(74,48-74,49); use=FStar.List.Pure.Properties.fst(82,10-82,11)
                     (BoxBool_proj_0
                      (Prims.uu___is_Nil
                       uu___604
                       x_cba92c9e7ed98e05ba288af655e27ea0_1
                       x_22074c7c50273f48fda47dc980ee9e51_3)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 x_cba92c9e7ed98e05ba288af655e27ea0_1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1))
                           ;; def=FStar.List.Pure.Properties.fst(74,48-84,13); use=FStar.List.Pure.Properties.fst(82,10-84,13)
                           (=
                            x_22074c7c50273f48fda47dc980ee9e51_3
                            (Prims.Cons uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1 @x4 @x5)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(84,38-84,43)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(84,38-84,43)
                            (>=
                             (BoxInt_proj_0
                              (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                             (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.nat)
                               ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                               (=
                                @x6
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                 (BoxInt 1))))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                              (and
                               ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                               (or
                                label_7
                                ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                (Valid
                                 ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  Prims.nat
                                  Prims.nat
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                   (BoxInt 1))
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                                ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                (and
                                 ;; def=FStar.List.Pure.Properties.fst(74,40-74,41); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                 (Valid
                                  ;; def=FStar.List.Pure.Properties.fst(74,40-74,41); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                  (Prims.op_Equals_Equals_Equals
                                   U_zero
                                   Prims.nat
                                   Prims.nat
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                    (BoxInt 1))
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                                 ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                 (Valid
                                  ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(84,44-84,46)
                                  (Prims.precedes
                                   uu___604
                                   uu___604
                                   (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1)
                                   (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1)
                                   @x5
                                   x_22074c7c50273f48fda47dc980ee9e51_3))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (Prims.list uu___604 x_cba92c9e7ed98e05ba288af655e27ea0_1))
                                   ;; def=FStar.List.Pure.Properties.fst(74,48-84,13); use=FStar.List.Pure.Properties.fst(79,2-84,46)
                                   (= @x5 @x7))
                                  ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                  (and
                                   ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                   (or
                                    label_8
                                    ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                    (<=
                                     (BoxInt_proj_0
                                      (Prims.op_Subtraction
                                       x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                       (BoxInt 1)))
                                     (BoxInt_proj_0
                                      (FStar.List.Tot.Base.length
                                       uu___604
                                       x_cba92c9e7ed98e05ba288af655e27ea0_1
                                       @x5))))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                   (forall ((@x8 Term))
                                    (! (implies
                                      (and
                                       (HasType @x8 Prims.unit)
                                       (let
                                         ((@lb9
                                           (FStar.List.Tot.Base.splitAt
                                            uu___604
                                            x_cba92c9e7ed98e05ba288af655e27ea0_1
                                            (Prims.op_Subtraction
                                             x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                             (BoxInt 1))
                                            @x5)))
                                        ;; def=FStar.List.Pure.Properties.fst(78,14-78,48); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                        (and
                                         ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                         (=
                                          (FStar.List.Tot.Base.append
                                           uu___604
                                           x_cba92c9e7ed98e05ba288af655e27ea0_1
                                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
                                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
                                          @x5)
                                         ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                         (=
                                          (FStar.List.Tot.Base.length
                                           uu___604
                                           x_cba92c9e7ed98e05ba288af655e27ea0_1
                                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                          (Prims.op_Subtraction
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                           (BoxInt 1))))))
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(84,17-84,37)
                                       (ApplyTT @x3 @x8)))
                                     :qid @query.17))))
                                 :qid @query.16))))
                             :qid @query.15))))
                         :qid @query.14)))
                      :qid @query.13)))))
                 :qid @query.10)))
              :qid @query.9)))))
         :qid @query.6)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___604 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_faf022e205b59af072d6782dbb7b3c27 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(74,40-84,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
  :named refinement_kinding_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(74,40-84,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x5))
      ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(74,40-84,46)
      ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(74,40-84,46)
      (or
       ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(79,2-84,46)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(79,2-84,46)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x4))
       ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(74,40-84,46)
       (and
        ;; def=FStar.List.Pure.Properties.fst(74,40-74,41); use=FStar.List.Pure.Properties.fst(74,40-74,41)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(74,40-74,41); use=FStar.List.Pure.Properties.fst(74,40-74,41)
         (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x3 @x4))
        ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(79,2-84,46)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(79,2-84,46); use=FStar.List.Pure.Properties.fst(79,2-84,46)
         (Prims.precedes @u2 @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x6) @x1 @x7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
  :named refinement_interpretation_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
; haseq for Tm_refine_faf022e205b59af072d6782dbb7b3c27
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(74,40-84,46); use=FStar.List.Pure.Properties.fst(74,40-84,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_faf022e205b59af072d6782dbb7b3c27))
  :named haseqTm_refine_faf022e205b59af072d6782dbb7b3c27))
; Encoding query formula : forall (a: Type)
;   (n: Prims.nat)
;   (l: Prims.list a)
;   (a: Type)
;   (n: Prims.nat)
;   (l: Prims.list a {n << n \/ n === n /\ l << l})
;   (_: Prims.squash (n <= FStar.List.Tot.Base.length l)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list a & Prims.list a).
;     FStar.List.Tot.Base.splitAt n l == b ==>
;     (forall (b: Prims.list a) (b: Prims.list a).
;         b == (b, b) ==> b @ b == l ==> Prims.hasEq Prims.nat)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_append’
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
   ;; def=FStar.List.Pure.Properties.fst(74,0-84,46); use=FStar.List.Pure.Properties.fst(74,0-84,46)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___604))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.list uu___604 @x0))
       (HasType @x3 (Tm_type uu___604))
       (HasType @x4 Prims.nat)
       (HasType @x5 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 uu___604 @x4 @x1 @x3 @x0 @x2))
       (HasType
        @x6
        (Prims.squash
         (Prims.b2t (Prims.op_LessThanOrEqual @x4 (FStar.List.Tot.Base.length uu___604 @x3 @x5))))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(77,13-78,49)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (FStar.Pervasives.Native.tuple2
            uu___604
            uu___604
            (Prims.list uu___604 @x3)
            (Prims.list uu___604 @x3)))
          ;; def=FStar.List.Pure.Properties.fst(77,18-77,38); use=FStar.List.Pure.Properties.fst(77,18-77,38)
          (= (FStar.List.Tot.Base.splitAt uu___604 @x3 @x4 @x5) @x7))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(77,13-78,49)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 (Prims.list uu___604 @x3))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(77,13-78,49)
            (forall ((@x9 Term))
             (! (implies
               (and
                (HasType @x9 (Prims.list uu___604 @x3))
                ;; def=FStar.List.Pure.Properties.fst(77,18-77,24); use=FStar.List.Pure.Properties.fst(77,18-77,24)
                (=
                 @x7
                 (FStar.Pervasives.Native.Mktuple2
                  uu___604
                  uu___604
                  (Prims.list uu___604 @x3)
                  (Prims.list uu___604 @x3)
                  @x8
                  @x9))
                ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(78,14-78,31)
                (= (FStar.List.Tot.Base.append uu___604 @x3 @x8 @x9) @x5))
               ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(78,47-78,48)
               (or
                label_1
                ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(78,47-78,48)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(78,47-78,48)
                 (Prims.hasEq U_zero Prims.nat))))
              :qid @query.3)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_append, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___357 () Universe)
; t : Type (Type)
(declare-fun x_9b947f88f65857eca56e7e498f266b41_1 () Term)
; binder_x_9b947f88f65857eca56e7e498f266b41_1
;;; Fact-ids: 
(assert
 (! (HasType x_9b947f88f65857eca56e7e498f266b41_1 (Tm_type uu___357))
  :named binder_x_9b947f88f65857eca56e7e498f266b41_1))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_dda3ce7fe2da11caf7deafa59329bf4b_2 () Term)
; binder_x_dda3ce7fe2da11caf7deafa59329bf4b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_dda3ce7fe2da11caf7deafa59329bf4b_2
   (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
  :named binder_x_dda3ce7fe2da11caf7deafa59329bf4b_2))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_dda3ce7fe2da11caf7deafa59329bf4b_3 () Term)
; binder_x_dda3ce7fe2da11caf7deafa59329bf4b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_dda3ce7fe2da11caf7deafa59329bf4b_3
   (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
  :named binder_x_dda3ce7fe2da11caf7deafa59329bf4b_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.lemma_append_splitAt (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_append_splitAt@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length l1) (l1 @ l2) == (l1, l2) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (l1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l1) ==>
;         (forall (b: Prims.list t).
;             l1 == b ==>
;             Cons? l1 /\
;             (forall (any_result: Prims.list t).
;                 l1 == any_result ==>
;                 (forall (any_result: Prims.list t).
;                     FStar.List.Tot.Base.tl l1 == any_result ==>
;                     (FStar.List.Tot.Base.tl l1 << l1 \/ FStar.List.Tot.Base.tl l1 === l1 /\ l2 << l2
;                     ) /\
;                     (forall (any_result: Prims.list t).
;                         l2 == any_result ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl
;                                       l1))
;                               (FStar.List.Tot.Base.tl l1 @ l2) ==
;                             (FStar.List.Tot.Base.tl l1,
;                             l2) ==>
;                             k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_append_splitAt’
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
   ;; def=FStar.List.Pure.Properties.fst(92,2-94,40); use=FStar.List.Pure.Properties.fst(92,2-94,40)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(92,2-94,40)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Pure.Properties.fst(91,13-91,61); use=FStar.List.Pure.Properties.fst(92,2-94,40)
           (or
            label_2
            ;; def=FStar.List.Pure.Properties.fst(91,13-91,61); use=FStar.List.Pure.Properties.fst(92,2-94,40)
            (=
             (FStar.List.Tot.Base.splitAt
              uu___357
              x_9b947f88f65857eca56e7e498f266b41_1
              (FStar.List.Tot.Base.length
               uu___357
               x_9b947f88f65857eca56e7e498f266b41_1
               x_dda3ce7fe2da11caf7deafa59329bf4b_2)
              (FStar.List.Tot.Base.append
               uu___357
               x_9b947f88f65857eca56e7e498f266b41_1
               x_dda3ce7fe2da11caf7deafa59329bf4b_2
               x_dda3ce7fe2da11caf7deafa59329bf4b_3))
             (FStar.Pervasives.Native.Mktuple2
              uu___357
              uu___357
              (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
              (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
              x_dda3ce7fe2da11caf7deafa59329bf4b_2
              x_dda3ce7fe2da11caf7deafa59329bf4b_3))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(92,2-94,40)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(92,2-94,40)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(92,2-94,40)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(92,2-94,40)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(92,2-94,40)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(92,2-94,40)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(92,2-94,40)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(92,2-94,40)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(92,2-94,40)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(92,2-94,40)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(92,2-94,40)
         (and
          (implies
           ;; def=FStar.List.Pure.Properties.fst(89,40-93,6); use=FStar.List.Pure.Properties.fst(92,8-93,6)
           (=
            x_dda3ce7fe2da11caf7deafa59329bf4b_2
            (Prims.Nil uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(92,2-94,40)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(92,2-94,40)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(92,2-94,40)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(92,2-94,40)
           (not
            ;; def=FStar.List.Pure.Properties.fst(89,40-89,42); use=FStar.List.Pure.Properties.fst(92,8-92,10)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___357
              x_9b947f88f65857eca56e7e498f266b41_1
              x_dda3ce7fe2da11caf7deafa59329bf4b_2)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(92,2-94,40)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
               ;; def=FStar.List.Pure.Properties.fst(89,40-94,5); use=FStar.List.Pure.Properties.fst(92,8-94,5)
               (= x_dda3ce7fe2da11caf7deafa59329bf4b_2 @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(92,2-94,40)
              (and
               ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(94,34-94,36)
               (or
                label_3
                ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(94,34-94,36)
                (BoxBool_proj_0
                 (Prims.uu___is_Cons
                  uu___357
                  x_9b947f88f65857eca56e7e498f266b41_1
                  x_dda3ce7fe2da11caf7deafa59329bf4b_2)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(92,2-94,40)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
                   ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(92,2-94,40)
                   (= x_dda3ce7fe2da11caf7deafa59329bf4b_2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(92,2-94,40)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
                      ;; def=FStar.List.Pure.Properties.fst(89,40-94,37); use=FStar.List.Pure.Properties.fst(92,2-94,40)
                      (=
                       (FStar.List.Tot.Base.tl
                        uu___357
                        x_9b947f88f65857eca56e7e498f266b41_1
                        x_dda3ce7fe2da11caf7deafa59329bf4b_2)
                       @x4))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(92,2-94,40)
                     (and
                      ;; def=FStar.List.Pure.Properties.fst(89,40-94,40); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                      (or
                       label_4
                       ;; def=FStar.List.Pure.Properties.fst(92,2-94,40); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                       (Valid
                        ;; def=FStar.List.Pure.Properties.fst(92,2-94,40); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                        (Prims.precedes
                         uu___357
                         uu___357
                         (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                         (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                         (FStar.List.Tot.Base.tl
                          uu___357
                          x_9b947f88f65857eca56e7e498f266b41_1
                          x_dda3ce7fe2da11caf7deafa59329bf4b_2)
                         x_dda3ce7fe2da11caf7deafa59329bf4b_2))
                       ;; def=FStar.List.Pure.Properties.fst(89,40-94,40); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(89,40-89,42); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(89,40-89,42); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                         (Prims.op_Equals_Equals_Equals
                          uu___357
                          (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                          (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                          (FStar.List.Tot.Base.tl
                           uu___357
                           x_9b947f88f65857eca56e7e498f266b41_1
                           x_dda3ce7fe2da11caf7deafa59329bf4b_2)
                          x_dda3ce7fe2da11caf7deafa59329bf4b_2))
                        ;; def=FStar.List.Pure.Properties.fst(92,2-94,40); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(92,2-94,40); use=FStar.List.Pure.Properties.fst(94,38-94,40)
                         (Prims.precedes
                          uu___357
                          uu___357
                          (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                          (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                          x_dda3ce7fe2da11caf7deafa59329bf4b_3
                          x_dda3ce7fe2da11caf7deafa59329bf4b_3))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(92,2-94,40)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1))
                          ;; def=FStar.List.Pure.Properties.fst(89,43-89,45); use=FStar.List.Pure.Properties.fst(92,2-94,40)
                          (= x_dda3ce7fe2da11caf7deafa59329bf4b_3 @x5))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(94,9-94,29)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.List.Pure.Properties.fst(91,13-91,61); use=FStar.List.Pure.Properties.fst(94,9-94,29)
                             (=
                              (FStar.List.Tot.Base.splitAt
                               uu___357
                               x_9b947f88f65857eca56e7e498f266b41_1
                               (FStar.List.Tot.Base.length
                                uu___357
                                x_9b947f88f65857eca56e7e498f266b41_1
                                (FStar.List.Tot.Base.tl
                                 uu___357
                                 x_9b947f88f65857eca56e7e498f266b41_1
                                 x_dda3ce7fe2da11caf7deafa59329bf4b_2))
                               (FStar.List.Tot.Base.append
                                uu___357
                                x_9b947f88f65857eca56e7e498f266b41_1
                                (FStar.List.Tot.Base.tl
                                 uu___357
                                 x_9b947f88f65857eca56e7e498f266b41_1
                                 x_dda3ce7fe2da11caf7deafa59329bf4b_2)
                                x_dda3ce7fe2da11caf7deafa59329bf4b_3))
                              (FStar.Pervasives.Native.Mktuple2
                               uu___357
                               uu___357
                               (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                               (Prims.list uu___357 x_9b947f88f65857eca56e7e498f266b41_1)
                               (FStar.List.Tot.Base.tl
                                uu___357
                                x_9b947f88f65857eca56e7e498f266b41_1
                                x_dda3ce7fe2da11caf7deafa59329bf4b_2)
                               x_dda3ce7fe2da11caf7deafa59329bf4b_3)))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(94,9-94,29)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(94,9-94,29)
                             (ApplyTT @x1 @x6)))
                           :qid @query.9)))
                        :qid @query.8))))
                    :qid @query.7)))
                 :qid @query.6))))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_append_splitAt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
; universe local constant
(declare-fun uu___174 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0798f514f659af4d5c1006b9c1f544c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(98,46-98,68); use=FStar.List.Pure.Properties.fst(98,46-98,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
  :named refinement_kinding_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(98,46-98,68); use=FStar.List.Pure.Properties.fst(98,46-98,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(98,53-98,66); use=FStar.List.Pure.Properties.fst(98,53-98,66)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
  :named refinement_interpretation_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
; haseq for Tm_refine_0798f514f659af4d5c1006b9c1f544c5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(98,46-98,68); use=FStar.List.Pure.Properties.fst(98,46-98,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0798f514f659af4d5c1006b9c1f544c5))
  :named haseqTm_refine_0798f514f659af4d5c1006b9c1f544c5))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(99,2-99,68); use=FStar.List.Pure.Properties.fst(100,2-101,28)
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
; Encoding query formula : forall (t: Type)
;   (l: Prims.list t)
;   (l1: Prims.list t)
;   (l2: Prims.list t)
;   (n: Prims.nat{n <= FStar.List.Tot.Base.length l}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) l == l1 @ l2 ==> Prims.hasEq Prims.nat) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (FStar.List.Tot.Base.splitAt n l == (l1, l2) <==>
;             l == l1 @ l2 /\ FStar.List.Tot.Base.length l1 = n) ==>
;           p pure_result) ==>
;       n <= FStar.List.Tot.Base.length l /\
;       (forall (pure_result: Prims.unit).
;           (let l1, l2 = FStar.List.Tot.Base.splitAt n l in
;             l1 @ l2 == l /\ FStar.List.Tot.Base.length l1 = n) ==>
;           (forall (pure_result: Prims.unit).
;               FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length l1) (l1 @ l2) == (l1, l2) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_splitAt’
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
       (HasType @x0 (Tm_type uu___174))
       (HasType @x1 (Prims.list uu___174 @x0))
       (HasType @x2 (Prims.list uu___174 @x0))
       (HasType @x3 (Prims.list uu___174 @x0))
       (HasType @x4 (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 uu___174 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.List.Pure.Properties.fst(100,2-101,28); use=FStar.List.Pure.Properties.fst(100,2-101,28)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=FStar.List.Pure.Properties.fst(99,38-99,50); use=FStar.List.Pure.Properties.fst(100,2-101,28)
           (= @x1 (FStar.List.Tot.Base.op_At uu___174 @x0 @x2 @x3)))
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(99,66-99,67)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(100,2-101,28)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(100,2-101,28)
            (Prims.hasEq U_zero Prims.nat))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(100,2-101,28)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_2 (HasType @x6 Prims.unit))
               ;; def=FStar.List.Pure.Properties.fst(99,8-99,68); use=FStar.List.Pure.Properties.fst(100,2-101,28)
               (or
                label_3
                ;; def=FStar.List.Pure.Properties.fst(99,8-99,68); use=FStar.List.Pure.Properties.fst(100,2-101,28)
                (iff
                 ;; def=FStar.List.Pure.Properties.fst(99,9-99,32); use=FStar.List.Pure.Properties.fst(100,2-101,28)
                 (=
                  (FStar.List.Tot.Base.splitAt uu___174 @x0 @x4 @x1)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___174
                   uu___174
                   (Prims.list uu___174 @x0)
                   (Prims.list uu___174 @x0)
                   @x2
                   @x3))
                 ;; def=FStar.List.Pure.Properties.fst(99,38-99,67); use=FStar.List.Pure.Properties.fst(100,2-101,28)
                 (and
                  ;; def=FStar.List.Pure.Properties.fst(99,38-99,50); use=FStar.List.Pure.Properties.fst(100,2-101,28)
                  (= @x1 (FStar.List.Tot.Base.op_At uu___174 @x0 @x2 @x3))
                  ;; def=FStar.List.Pure.Properties.fst(99,54-99,67); use=FStar.List.Pure.Properties.fst(100,2-101,28)
                  (= (FStar.List.Tot.Base.length uu___174 @x0 @x2) @x4)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(100,2-101,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(100,2-101,28)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(100,2-101,28)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(100,2-101,28)
                (ApplyTT @x5 @x6)))
             :qid @query.3)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(100,2-100,22)
          (and
           ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(100,2-100,22)
           (or
            label_4
            ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(100,2-100,22)
            (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___174 @x0 @x1))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(100,2-100,22)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.unit)
               (let ((@lb7 (FStar.List.Tot.Base.splitAt uu___174 @x0 @x4 @x1)))
                ;; def=FStar.List.Pure.Properties.fst(78,14-78,48); use=FStar.List.Pure.Properties.fst(100,2-100,22)
                (and
                 ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(100,2-100,22)
                 (=
                  (FStar.List.Tot.Base.append
                   uu___174
                   @x0
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb7)
                   (FStar.Pervasives.Native.Mktuple2_@_2 @lb7))
                  @x1)
                 ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(100,2-100,22)
                 (=
                  (FStar.List.Tot.Base.length
                   uu___174
                   @x0
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
                  @x4))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(101,2-101,22)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 Prims.unit)
                  ;; def=FStar.List.Pure.Properties.fst(91,13-91,61); use=FStar.List.Pure.Properties.fst(101,2-101,22)
                  (=
                   (FStar.List.Tot.Base.splitAt
                    uu___174
                    @x0
                    (FStar.List.Tot.Base.length uu___174 @x0 @x2)
                    (FStar.List.Tot.Base.append uu___174 @x0 @x2 @x3))
                   (FStar.Pervasives.Native.Mktuple2
                    uu___174
                    uu___174
                    (Prims.list uu___174 @x0)
                    (Prims.list uu___174 @x0)
                    @x2
                    @x3)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(101,2-101,22)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(101,2-101,22)
                  (ApplyTT @x5 @x7)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.index (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.index.fuel_instrumented (Fuel Universe Term Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___722 () Universe)
; t : Type (Type)
(declare-fun x_9dd8cea931723250b9bc2a504d4b9ac6_1 () Term)
; binder_x_9dd8cea931723250b9bc2a504d4b9ac6_1
;;; Fact-ids: 
(assert
 (! (HasType x_9dd8cea931723250b9bc2a504d4b9ac6_1 (Tm_type uu___722))
  :named binder_x_9dd8cea931723250b9bc2a504d4b9ac6_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list t (Prims.list t)
(declare-fun x_b4f0d87ee710b5b74f2df80dc7e14234_3 () Term)
; binder_x_b4f0d87ee710b5b74f2df80dc7e14234_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_b4f0d87ee710b5b74f2df80dc7e14234_3
   (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
  :named binder_x_b4f0d87ee710b5b74f2df80dc7e14234_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_index_hd (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_index_hd@tok (Universe) Term)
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
(declare-fun Tm_refine_663fc527d058fc1d9cd3b59b100a84bd (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_663fc527d058fc1d9cd3b59b100a84bd))
  :named refinement_kinding_Tm_refine_663fc527d058fc1d9cd3b59b100a84bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd @u2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
      ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
      ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
      (or
       ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
        (Prims.precedes
         U_zero
         U_zero
         Prims.nat
         Prims.nat
         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
         x_bb4e1c9af0265270f8e7a5f250f730e2_2))
       ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
       (and
        ;; def=FStar.List.Pure.Properties.fst(106,42-106,43); use=FStar.List.Pure.Properties.fst(115,9-115,31)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(106,42-106,43); use=FStar.List.Pure.Properties.fst(115,9-115,31)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
          x_bb4e1c9af0265270f8e7a5f250f730e2_2))
        ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
          (Prims.list @u2 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
          @x1
          x_b4f0d87ee710b5b74f2df80dc7e14234_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd @u2)))
    :qid refinement_interpretation_Tm_refine_663fc527d058fc1d9cd3b59b100a84bd))
  :named refinement_interpretation_Tm_refine_663fc527d058fc1d9cd3b59b100a84bd))
; haseq for Tm_refine_663fc527d058fc1d9cd3b59b100a84bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,9-115,31)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd @u0)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_9dd8cea931723250b9bc2a504d4b9ac6_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd @u0))))
    :qid haseqTm_refine_663fc527d058fc1d9cd3b59b100a84bd))
  :named haseqTm_refine_663fc527d058fc1d9cd3b59b100a84bd))
; Encoding query formula : (forall (_: Prims.squash (n < FStar.List.Tot.Base.length l)).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list t & Prims.list t).
;       FStar.List.Tot.Base.splitAt n l == b ==>
;       (forall (b: Prims.list t) (b: Prims.list t).
;           b == (b, b) ==>
;           (forall (pure_result: Prims.unit).
;               (let l_1, l_2 = FStar.List.Tot.Base.splitAt n l in
;                 (match FStar.List.Tot.Base.length l < n with
;                   | true ->
;                     FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                     FStar.List.Tot.Base.length l_2 == 0
;                   | _ ->
;                     FStar.List.Tot.Base.length l_1 == n /\
;                     FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - n)
;                 <:
;                 Prims.prop) ==>
;               FStar.List.Tot.Base.length b > 0 ==>
;               Cons? b /\
;               (forall (any_result: Prims.list t).
;                   b == any_result ==>
;                   (forall (any_result: t).
;                       FStar.List.Tot.Base.hd b == any_result ==> n < FStar.List.Tot.Base.length l)))
;       )) /\
; (forall (p: Prims.pure_post Prims.unit).
;     n < FStar.List.Tot.Base.length l /\
;     (forall (pure_result: Prims.unit).
;         (let _, l2 = FStar.List.Tot.Base.splitAt n l in
;           FStar.List.Tot.Base.length l2 > 0 /\
;           FStar.List.Tot.Base.hd l2 == FStar.List.Tot.Base.index l n) ==>
;         p pure_result) ==>
;     (forall (b: Prims.list t).
;         l == b ==>
;         (~(Cons? b) ==> Prims.l_False) /\
;         (forall (b: t) (b: Prims.list t).
;             b == b :: b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                 (n == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;                 (~(n = 0) ==>
;                   (forall (b: Prims.int).
;                       n == b ==>
;                       n - 1 >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == n - 1 ==>
;                           Cons? l /\
;                           (forall (any_result: Prims.list t).
;                               l == any_result ==>
;                               (forall (any_result: Prims.list t).
;                                   FStar.List.Tot.Base.tl l == any_result ==>
;                                   (n - 1 << n \/ n - 1 === n /\ FStar.List.Tot.Base.tl l << l) /\
;                                   (forall (return_val:
;                                       l: Prims.list t {n - 1 << n \/ n - 1 === n /\ l << l}).
;                                       return_val == FStar.List.Tot.Base.tl l ==>
;                                       FStar.List.Tot.Base.tl l == return_val ==>
;                                       n - 1 < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                                       (forall (pure_result: Prims.unit).
;                                           (let _, l2 =
;                                               FStar.List.Tot.Base.splitAt (n - 1)
;                                                 (FStar.List.Tot.Base.tl l)
;                                             in
;                                             FStar.List.Tot.Base.length l2 > 0 /\
;                                             FStar.List.Tot.Base.hd l2 ==
;                                             FStar.List.Tot.Base.index (FStar.List.Tot.Base.tl l)
;                                               (n - 1)) ==>
;                                           k pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_index_hd’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
    (forall ((@x0 Term))
     (! (implies
       (HasType
        @x0
        (Prims.squash
         (Prims.b2t
          (Prims.op_LessThan
           x_bb4e1c9af0265270f8e7a5f250f730e2_2
           (FStar.List.Tot.Base.length
            uu___722
            x_9dd8cea931723250b9bc2a504d4b9ac6_1
            x_b4f0d87ee710b5b74f2df80dc7e14234_3)))))
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple2
             uu___722
             uu___722
             (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
             (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1)))
           ;; def=FStar.List.Pure.Properties.fst(109,18-109,38); use=FStar.List.Pure.Properties.fst(111,53-115,46)
           (=
            (FStar.List.Tot.Base.splitAt
             uu___722
             x_9dd8cea931723250b9bc2a504d4b9ac6_1
             x_bb4e1c9af0265270f8e7a5f250f730e2_2
             x_b4f0d87ee710b5b74f2df80dc7e14234_3)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
                 ;; def=FStar.List.Pure.Properties.fst(109,18-109,24); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                 (=
                  @x1
                  (FStar.Pervasives.Native.Mktuple2
                   uu___722
                   uu___722
                   (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
                   (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
                   @x2
                   @x3)))
                ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    (let
                      ((@lb5
                        (FStar.List.Tot.Base.splitAt
                         uu___722
                         x_9dd8cea931723250b9bc2a504d4b9ac6_1
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                         x_b4f0d87ee710b5b74f2df80dc7e14234_3)))
                     (let
                       ((@lb6
                         (Prims.op_LessThan
                          (FStar.List.Tot.Base.length
                           uu___722
                           x_9dd8cea931723250b9bc2a504d4b9ac6_1
                           x_b4f0d87ee710b5b74f2df80dc7e14234_3)
                          x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
                      (ite
                       (= @lb6 (BoxBool true))
                       ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___722
                          x_9dd8cea931723250b9bc2a504d4b9ac6_1
                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                         (FStar.List.Tot.Base.length
                          uu___722
                          x_9dd8cea931723250b9bc2a504d4b9ac6_1
                          x_b4f0d87ee710b5b74f2df80dc7e14234_3))
                        ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___722
                          x_9dd8cea931723250b9bc2a504d4b9ac6_1
                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                         (BoxInt 0)))
                       ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___722
                          x_9dd8cea931723250b9bc2a504d4b9ac6_1
                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2)
                        ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___722
                          x_9dd8cea931723250b9bc2a504d4b9ac6_1
                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                         (Prims.op_Subtraction
                          (FStar.List.Tot.Base.length
                           uu___722
                           x_9dd8cea931723250b9bc2a504d4b9ac6_1
                           x_b4f0d87ee710b5b74f2df80dc7e14234_3)
                          x_bb4e1c9af0265270f8e7a5f250f730e2_2))))))
                    ;; def=FStar.List.Pure.Properties.fst(111,14-111,27); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                    (>
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1 @x3))
                     (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(111,34-111,36)
                    (or
                     label_1
                     ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                     (BoxBool_proj_0
                      (Prims.uu___is_Cons uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1 @x3)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
                        ;; def=FStar.List.Tot.Base.fst(38,8-38,9); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (= @x3 @x5))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
                           ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                           (=
                            (FStar.List.Tot.Base.hd
                             uu___722
                             x_9dd8cea931723250b9bc2a504d4b9ac6_1
                             @x3)
                            @x6))
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(106,42-106,43)
                          (or
                           label_2
                           ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                           (<
                            (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
                            (BoxInt_proj_0
                             (FStar.List.Tot.Base.length
                              uu___722
                              x_9dd8cea931723250b9bc2a504d4b9ac6_1
                              x_b4f0d87ee710b5b74f2df80dc7e14234_3)))))
                         :qid @query.6)))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.List.Pure.Properties.fst(108,14-108,28); use=FStar.List.Pure.Properties.fst(111,53-115,46)
        (<
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___722
           x_9dd8cea931723250b9bc2a504d4b9ac6_1
           x_b4f0d87ee710b5b74f2df80dc7e14234_3)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(111,53-115,46)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_3 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.splitAt
                 uu___722
                 x_9dd8cea931723250b9bc2a504d4b9ac6_1
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_b4f0d87ee710b5b74f2df80dc7e14234_3)))
             ;; def=FStar.List.Pure.Properties.fst(111,14-111,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
             (and
              ;; def=FStar.List.Pure.Properties.fst(111,14-111,27); use=FStar.List.Pure.Properties.fst(111,53-115,46)
              (or
               label_4
               ;; def=FStar.List.Pure.Properties.fst(111,14-111,27); use=FStar.List.Pure.Properties.fst(111,53-115,46)
               (>
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___722
                  x_9dd8cea931723250b9bc2a504d4b9ac6_1
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
                (BoxInt_proj_0 (BoxInt 0))))
              ;; def=FStar.List.Pure.Properties.fst(111,31-111,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
              (or
               label_5
               ;; def=FStar.List.Pure.Properties.fst(111,31-111,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
               (=
                (FStar.List.Tot.Base.hd
                 uu___722
                 x_9dd8cea931723250b9bc2a504d4b9ac6_1
                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))
                (FStar.List.Tot.Base.index
                 uu___722
                 x_9dd8cea931723250b9bc2a504d4b9ac6_1
                 x_b4f0d87ee710b5b74f2df80dc7e14234_3
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(111,53-115,46)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(111,53-115,46)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(111,53-115,46)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(111,53-115,46)
             (ApplyTT @x0 @x1)))
          :qid @query.8)))
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
           ;; def=FStar.List.Pure.Properties.fst(106,50-112,13); use=FStar.List.Pure.Properties.fst(112,6-112,17)
           (= x_b4f0d87ee710b5b74f2df80dc7e14234_3 @x1))
          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(112,6-112,13); use=FStar.List.Pure.Properties.fst(112,6-112,13)
            (not
             ;; def=FStar.List.Pure.Properties.fst(112,6-112,13); use=FStar.List.Pure.Properties.fst(112,6-112,13)
             (BoxBool_proj_0 (Prims.uu___is_Cons uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1 @x1)))
            label_6)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
                  ;; def=FStar.List.Pure.Properties.fst(112,6-112,13); use=FStar.List.Pure.Properties.fst(112,6-112,13)
                  (= @x1 (Prims.Cons uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1 @x2 @x3)))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                     (forall ((@x5 Term))
                      (! (implies
                        ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (Valid
                         ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                         (ApplyTT @x0 @x5))
                        ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                         (ApplyTT @x4 @x5)))
                       :weight 0
                       :pattern ((ApplyTT @x4 @x5))
                       :qid @query.13)))
                    ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                    (and
                     (implies
                      ;; def=FStar.List.Pure.Properties.fst(106,42-114,5); use=FStar.List.Pure.Properties.fst(113,8-114,5)
                      (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType @x5 Prims.unit)
                         ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                          (ApplyTT @x4 @x5)))
                        :qid @query.14)))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                      (not
                       ;; def=FStar.List.Pure.Properties.fst(106,42-114,5); use=FStar.List.Pure.Properties.fst(113,8-114,5)
                       (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.int)
                          ;; def=FStar.List.Pure.Properties.fst(106,42-115,5); use=FStar.List.Pure.Properties.fst(113,8-115,5)
                          (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(115,32-115,39)
                          (or
                           label_7
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(115,32-115,39)
                           (>=
                            (BoxInt_proj_0
                             (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                              (=
                               @x6
                               (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                             (and
                              ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(115,44-115,45)
                              (or
                               label_8
                               ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(115,44-115,45)
                               (BoxBool_proj_0
                                (Prims.uu___is_Cons
                                 uu___722
                                 x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                 x_b4f0d87ee710b5b74f2df80dc7e14234_3)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
                                  ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                  (= x_b4f0d87ee710b5b74f2df80dc7e14234_3 @x7))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x8
                                      (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1))
                                     ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                     (=
                                      (FStar.List.Tot.Base.tl
                                       uu___722
                                       x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                       x_b4f0d87ee710b5b74f2df80dc7e14234_3)
                                      @x8))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                    (and
                                     ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                     (or
                                      label_9
                                      ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                      (Valid
                                       ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                       (Prims.precedes
                                        U_zero
                                        U_zero
                                        Prims.nat
                                        Prims.nat
                                        (Prims.op_Subtraction
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                         (BoxInt 1))
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                                      ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                      (and
                                       ;; def=FStar.List.Pure.Properties.fst(106,42-106,43); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                       (Valid
                                        ;; def=FStar.List.Pure.Properties.fst(106,42-106,43); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                        (Prims.op_Equals_Equals_Equals
                                         U_zero
                                         Prims.nat
                                         Prims.nat
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                          (BoxInt 1))
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                                       ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                       (Valid
                                        ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(115,40-115,46)
                                        (Prims.precedes
                                         uu___722
                                         uu___722
                                         (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
                                         (Prims.list uu___722 x_9dd8cea931723250b9bc2a504d4b9ac6_1)
                                         (FStar.List.Tot.Base.tl
                                          uu___722
                                          x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                          x_b4f0d87ee710b5b74f2df80dc7e14234_3)
                                         x_b4f0d87ee710b5b74f2df80dc7e14234_3))))
                                     ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x9
                                          (Tm_refine_663fc527d058fc1d9cd3b59b100a84bd uu___722))
                                         ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                         (=
                                          @x9
                                          (FStar.List.Tot.Base.tl
                                           uu___722
                                           x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                           x_b4f0d87ee710b5b74f2df80dc7e14234_3))
                                         ;; def=FStar.List.Pure.Properties.fst(106,50-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
                                         (=
                                          (FStar.List.Tot.Base.tl
                                           uu___722
                                           x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                           x_b4f0d87ee710b5b74f2df80dc7e14234_3)
                                          @x9))
                                        ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                        (and
                                         ;; def=FStar.List.Pure.Properties.fst(108,14-108,28); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                         (or
                                          label_10
                                          ;; def=FStar.List.Pure.Properties.fst(108,14-108,28); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                          (<
                                           (BoxInt_proj_0
                                            (Prims.op_Subtraction
                                             x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                             (BoxInt 1)))
                                           (BoxInt_proj_0
                                            (FStar.List.Tot.Base.length
                                             uu___722
                                             x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                             (FStar.List.Tot.Base.tl
                                              uu___722
                                              x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                              x_b4f0d87ee710b5b74f2df80dc7e14234_3)))))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 Prims.unit)
                                             (let
                                               ((@lb11
                                                 (FStar.List.Tot.Base.splitAt
                                                  uu___722
                                                  x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                                  (Prims.op_Subtraction
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                                   (BoxInt 1))
                                                  (FStar.List.Tot.Base.tl
                                                   uu___722
                                                   x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                                   x_b4f0d87ee710b5b74f2df80dc7e14234_3))))
                                              ;; def=FStar.List.Pure.Properties.fst(111,14-111,49); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                              (and
                                               ;; def=FStar.List.Pure.Properties.fst(111,14-111,27); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                               (>
                                                (BoxInt_proj_0
                                                 (FStar.List.Tot.Base.length
                                                  uu___722
                                                  x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb11)))
                                                (BoxInt_proj_0 (BoxInt 0)))
                                               ;; def=FStar.List.Pure.Properties.fst(111,31-111,49); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                               (=
                                                (FStar.List.Tot.Base.hd
                                                 uu___722
                                                 x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb11))
                                                (FStar.List.Tot.Base.index
                                                 uu___722
                                                 x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                                 (FStar.List.Tot.Base.tl
                                                  uu___722
                                                  x_9dd8cea931723250b9bc2a504d4b9ac6_1
                                                  x_b4f0d87ee710b5b74f2df80dc7e14234_3)
                                                 (Prims.op_Subtraction
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                                  (BoxInt 1)))))))
                                            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(115,9-115,31)
                                             (ApplyTT @x4 @x10)))
                                           :qid @query.20))))
                                       :qid @query.19))))
                                   :qid @query.18)))
                                :qid @query.17))))
                            :qid @query.16))))
                        :qid @query.15)))))
                   :qid @query.12)))
                :qid @query.11)))
             :qid @query.10))))
         :qid @query.9)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_index_hd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___722 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_faf022e205b59af072d6782dbb7b3c27 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(106,42-115,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
  :named refinement_kinding_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(106,42-115,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x5))
      ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(106,42-115,46)
      ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(106,42-115,46)
      (or
       ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x4))
       ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(106,42-115,46)
       (and
        ;; def=FStar.List.Pure.Properties.fst(106,42-106,43); use=FStar.List.Pure.Properties.fst(106,42-106,43)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(106,42-106,43); use=FStar.List.Pure.Properties.fst(106,42-106,43)
         (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x3 @x4))
        ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(111,53-115,46); use=FStar.List.Pure.Properties.fst(111,53-115,46)
         (Prims.precedes @u2 @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x6) @x1 @x7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
  :named refinement_interpretation_Tm_refine_faf022e205b59af072d6782dbb7b3c27))
; haseq for Tm_refine_faf022e205b59af072d6782dbb7b3c27
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(106,42-115,46); use=FStar.List.Pure.Properties.fst(106,42-115,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_faf022e205b59af072d6782dbb7b3c27))
  :named haseqTm_refine_faf022e205b59af072d6782dbb7b3c27))
; Encoding query formula : forall (t: Type)
;   (n: Prims.nat)
;   (l: Prims.list t)
;   (t: Type)
;   (n: Prims.nat)
;   (l: Prims.list t {n << n \/ n === n /\ l << l})
;   (_: Prims.squash (n < FStar.List.Tot.Base.length l)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list t & Prims.list t).
;     FStar.List.Tot.Base.splitAt n l == b ==>
;     (forall (b: Prims.list t) (b: Prims.list t).
;         b == (b, b) ==>
;         (forall (pure_result: Prims.unit).
;             (let l_1, l_2 = FStar.List.Tot.Base.splitAt n l in
;               (match FStar.List.Tot.Base.length l < n with
;                 | true ->
;                   FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                   FStar.List.Tot.Base.length l_2 == 0
;                 | _ ->
;                   FStar.List.Tot.Base.length l_1 == n /\
;                   FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - n)
;               <:
;               Prims.prop) ==>
;             FStar.List.Tot.Base.length b > 0 ==>
;             Cons? b /\
;             (forall (any_result: Prims.list t).
;                 b == any_result ==>
;                 (forall (any_result: t).
;                     FStar.List.Tot.Base.hd b == any_result ==> n < FStar.List.Tot.Base.length l))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_index_hd’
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
   ;; def=FStar.List.Pure.Properties.fst(106,0-115,46); use=FStar.List.Pure.Properties.fst(106,0-115,46)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___722))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.list uu___722 @x0))
       (HasType @x3 (Tm_type uu___722))
       (HasType @x4 Prims.nat)
       (HasType @x5 (Tm_refine_faf022e205b59af072d6782dbb7b3c27 uu___722 @x4 @x1 @x3 @x0 @x2))
       (HasType
        @x6
        (Prims.squash
         (Prims.b2t (Prims.op_LessThan @x4 (FStar.List.Tot.Base.length uu___722 @x3 @x5))))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(109,13-111,50)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (FStar.Pervasives.Native.tuple2
            uu___722
            uu___722
            (Prims.list uu___722 @x3)
            (Prims.list uu___722 @x3)))
          ;; def=FStar.List.Pure.Properties.fst(109,18-109,38); use=FStar.List.Pure.Properties.fst(109,18-109,38)
          (= (FStar.List.Tot.Base.splitAt uu___722 @x3 @x4 @x5) @x7))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(109,13-111,50)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 (Prims.list uu___722 @x3))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(109,13-111,50)
            (forall ((@x9 Term))
             (! (implies
               (and
                (HasType @x9 (Prims.list uu___722 @x3))
                ;; def=FStar.List.Pure.Properties.fst(109,18-109,24); use=FStar.List.Pure.Properties.fst(109,18-109,24)
                (=
                 @x7
                 (FStar.Pervasives.Native.Mktuple2
                  uu___722
                  uu___722
                  (Prims.list uu___722 @x3)
                  (Prims.list uu___722 @x3)
                  @x8
                  @x9)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(110,14-110,28)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 Prims.unit)
                   (let ((@lb11 (FStar.List.Tot.Base.splitAt uu___722 @x3 @x4 @x5)))
                    (let
                      ((@lb12 (Prims.op_LessThan (FStar.List.Tot.Base.length uu___722 @x3 @x5) @x4)))
                     (ite
                      (= @lb12 (BoxBool true))
                      ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(110,14-110,28)
                      (and
                       ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(110,14-110,28)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___722
                         @x3
                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb11))
                        (FStar.List.Tot.Base.length uu___722 @x3 @x5))
                       ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(110,14-110,28)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___722
                         @x3
                         (FStar.Pervasives.Native.Mktuple2_@_2 @lb11))
                        (BoxInt 0)))
                      ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(110,14-110,28)
                      (and
                       ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(110,14-110,28)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___722
                         @x3
                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb11))
                        @x4)
                       ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(110,14-110,28)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___722
                         @x3
                         (FStar.Pervasives.Native.Mktuple2_@_2 @lb11))
                        (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___722 @x3 @x5) @x4))))))
                   ;; def=FStar.List.Pure.Properties.fst(111,14-111,27); use=FStar.List.Pure.Properties.fst(111,14-111,27)
                   (>
                    (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___722 @x3 @x9))
                    (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(111,14-111,49)
                  (and
                   ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(111,34-111,36)
                   (or
                    label_1
                    ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(111,34-111,36)
                    (BoxBool_proj_0 (Prims.uu___is_Cons uu___722 @x3 @x9)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,14-111,49)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType @x11 (Prims.list uu___722 @x3))
                       ;; def=FStar.List.Tot.Base.fst(38,8-38,9); use=FStar.List.Pure.Properties.fst(111,14-111,49)
                       (= @x9 @x11))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(111,14-111,49)
                      (forall ((@x12 Term))
                       (! (implies
                         (and
                          (HasType @x12 @x3)
                          ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(111,14-111,49)
                          (= (FStar.List.Tot.Base.hd uu___722 @x3 @x9) @x12))
                         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(111,48-111,49)
                         (or
                          label_2
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(111,48-111,49)
                          (<
                           (BoxInt_proj_0 @x4)
                           (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___722 @x3 @x5)))))
                        :qid @query.6)))
                     :qid @query.5))))
                 :qid @query.4)))
              :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_index_hd, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___800 () Universe)
; t : Type (Type)
(declare-fun x_ef18e817264a67658a10d082da8bbb40_1 () Term)
; binder_x_ef18e817264a67658a10d082da8bbb40_1
;;; Fact-ids: 
(assert
 (! (HasType x_ef18e817264a67658a10d082da8bbb40_1 (Tm_type uu___800))
  :named binder_x_ef18e817264a67658a10d082da8bbb40_1))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_36197d8fe849d7a200f5b61be8a869f4_2 () Term)
; binder_x_36197d8fe849d7a200f5b61be8a869f4_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_36197d8fe849d7a200f5b61be8a869f4_2
   (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1))
  :named binder_x_36197d8fe849d7a200f5b61be8a869f4_2))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_36197d8fe849d7a200f5b61be8a869f4_3 () Term)
; binder_x_36197d8fe849d7a200f5b61be8a869f4_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_36197d8fe849d7a200f5b61be8a869f4_3
   (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1))
  :named binder_x_36197d8fe849d7a200f5b61be8a869f4_3))
; i : i: Prims.nat{i <= FStar.List.Tot.Base.length l1 /\ i <= FStar.List.Tot.Base.length l2} (i: Prims.nat{i <= FStar.List.Tot.Base.length l1 /\ i <= FStar.List.Tot.Base.length l2})
(declare-fun x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4 () Term)
(declare-fun Tm_refine_aad600c9c465ecaab34ff1d00f88929a (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(121,29-121,70)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_aad600c9c465ecaab34ff1d00f88929a @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aad600c9c465ecaab34ff1d00f88929a @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aad600c9c465ecaab34ff1d00f88929a))
  :named refinement_kinding_Tm_refine_aad600c9c465ecaab34ff1d00f88929a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(121,29-121,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aad600c9c465ecaab34ff1d00f88929a @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(121,36-121,50)
      (<=
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_ef18e817264a67658a10d082da8bbb40_1
         x_36197d8fe849d7a200f5b61be8a869f4_2)))
      ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(121,54-121,68)
      (<=
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_ef18e817264a67658a10d082da8bbb40_1
         x_36197d8fe849d7a200f5b61be8a869f4_3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aad600c9c465ecaab34ff1d00f88929a @u2)))
    :qid refinement_interpretation_Tm_refine_aad600c9c465ecaab34ff1d00f88929a))
  :named refinement_interpretation_Tm_refine_aad600c9c465ecaab34ff1d00f88929a))
; haseq for Tm_refine_aad600c9c465ecaab34ff1d00f88929a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(121,29-121,70)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aad600c9c465ecaab34ff1d00f88929a @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aad600c9c465ecaab34ff1d00f88929a @u0))))
    :qid haseqTm_refine_aad600c9c465ecaab34ff1d00f88929a))
  :named haseqTm_refine_aad600c9c465ecaab34ff1d00f88929a))
; binder_x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
   (Tm_refine_aad600c9c465ecaab34ff1d00f88929a uu___800))
  :named binder_x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4))
; j : j: Prims.nat{j <= i} (j: Prims.nat{j <= i})
(declare-fun x_9d3e80ab53ae5c33090e096852fed2bc_5 () Term)
(declare-fun Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,71-121,86); use=FStar.List.Pure.Properties.fst(121,71-121,86)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(121,78-121,84)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c))
    :qid refinement_interpretation_Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c))
  :named refinement_interpretation_Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c))
; haseq for Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_e9f1a2332883d6e4a5d129e594cbc65c))
; binder_x_9d3e80ab53ae5c33090e096852fed2bc_5
;;; Fact-ids: 
(assert
 (! (HasType x_9d3e80ab53ae5c33090e096852fed2bc_5 Tm_refine_e9f1a2332883d6e4a5d129e594cbc65c)
  :named binder_x_9d3e80ab53ae5c33090e096852fed2bc_5))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.List.Pure.Properties.lemma_splitAt_shorten_left
 (Universe Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_shorten_left@tok (Universe) Term)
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
(declare-fun Tm_refine_1507283ac584730c758d71e393f38a33 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(128,4-128,30)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_1507283ac584730c758d71e393f38a33 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1507283ac584730c758d71e393f38a33 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1507283ac584730c758d71e393f38a33))
  :named refinement_kinding_Tm_refine_1507283ac584730c758d71e393f38a33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(128,4-128,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1507283ac584730c758d71e393f38a33 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(128,4-128,30)
      (<=
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_ef18e817264a67658a10d082da8bbb40_1
         (FStar.List.Tot.Base.tl
          @u2
          x_ef18e817264a67658a10d082da8bbb40_1
          x_36197d8fe849d7a200f5b61be8a869f4_2))))
      ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(128,4-128,30)
      (<=
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_ef18e817264a67658a10d082da8bbb40_1
         (FStar.List.Tot.Base.tl
          @u2
          x_ef18e817264a67658a10d082da8bbb40_1
          x_36197d8fe849d7a200f5b61be8a869f4_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1507283ac584730c758d71e393f38a33 @u2)))
    :qid refinement_interpretation_Tm_refine_1507283ac584730c758d71e393f38a33))
  :named refinement_interpretation_Tm_refine_1507283ac584730c758d71e393f38a33))
; haseq for Tm_refine_1507283ac584730c758d71e393f38a33
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(128,4-128,30)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1507283ac584730c758d71e393f38a33 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1507283ac584730c758d71e393f38a33 @u0))))
    :qid haseqTm_refine_1507283ac584730c758d71e393f38a33))
  :named haseqTm_refine_1507283ac584730c758d71e393f38a33))
(declare-fun Tm_refine_660f984a085718af743c8ae90c03d758 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_660f984a085718af743c8ae90c03d758 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_660f984a085718af743c8ae90c03d758 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_660f984a085718af743c8ae90c03d758))
  :named refinement_kinding_Tm_refine_660f984a085718af743c8ae90c03d758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_660f984a085718af743c8ae90c03d758 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(128,4-128,30)
      (<=
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (Prims.op_Subtraction x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4 (BoxInt 1))))
      ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
      ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
      (or
       ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
         (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
         (FStar.List.Tot.Base.tl
          @u2
          x_ef18e817264a67658a10d082da8bbb40_1
          x_36197d8fe849d7a200f5b61be8a869f4_2)
         x_36197d8fe849d7a200f5b61be8a869f4_2))
       ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
       (and
        ;; def=FStar.List.Pure.Properties.fst(121,15-121,17); use=FStar.List.Pure.Properties.fst(128,4-128,30)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(121,15-121,17); use=FStar.List.Pure.Properties.fst(128,4-128,30)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
          (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
          (FStar.List.Tot.Base.tl
           @u2
           x_ef18e817264a67658a10d082da8bbb40_1
           x_36197d8fe849d7a200f5b61be8a869f4_2)
          x_36197d8fe849d7a200f5b61be8a869f4_2))
        ;; def=FStar.List.Pure.Properties.fst(121,18-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
        (or
         ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
         (Valid
          ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
          (Prims.precedes
           @u2
           @u2
           (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
           (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
           (FStar.List.Tot.Base.tl
            @u2
            x_ef18e817264a67658a10d082da8bbb40_1
            x_36197d8fe849d7a200f5b61be8a869f4_3)
           x_36197d8fe849d7a200f5b61be8a869f4_3))
         ;; def=FStar.List.Pure.Properties.fst(121,18-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
         (and
          ;; def=FStar.List.Pure.Properties.fst(121,18-121,20); use=FStar.List.Pure.Properties.fst(128,4-128,30)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(121,18-121,20); use=FStar.List.Pure.Properties.fst(128,4-128,30)
           (Prims.op_Equals_Equals_Equals
            @u2
            (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
            (Prims.list @u2 x_ef18e817264a67658a10d082da8bbb40_1)
            (FStar.List.Tot.Base.tl
             @u2
             x_ef18e817264a67658a10d082da8bbb40_1
             x_36197d8fe849d7a200f5b61be8a869f4_3)
            x_36197d8fe849d7a200f5b61be8a869f4_3))
          ;; def=FStar.List.Pure.Properties.fst(121,30-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
          (or
           ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
           (Valid
            ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
            (Prims.precedes
             U_zero
             U_zero
             Prims.nat
             Prims.nat
             (Prims.op_Subtraction x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4 (BoxInt 1))
             x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4))
           ;; def=FStar.List.Pure.Properties.fst(121,30-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
           (and
            ;; def=FStar.List.Pure.Properties.fst(121,30-121,31); use=FStar.List.Pure.Properties.fst(128,4-128,30)
            (Valid
             ;; def=FStar.List.Pure.Properties.fst(121,30-121,31); use=FStar.List.Pure.Properties.fst(128,4-128,30)
             (Prims.op_Equals_Equals_Equals
              U_zero
              Prims.nat
              Prims.nat
              (Prims.op_Subtraction x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4 (BoxInt 1))
              x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4))
            ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
            (Valid
             ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
             (Prims.precedes
              U_zero
              U_zero
              Prims.nat
              Prims.nat
              @x1
              x_9d3e80ab53ae5c33090e096852fed2bc_5))))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_660f984a085718af743c8ae90c03d758 @u2)))
    :qid refinement_interpretation_Tm_refine_660f984a085718af743c8ae90c03d758))
  :named refinement_interpretation_Tm_refine_660f984a085718af743c8ae90c03d758))
; haseq for Tm_refine_660f984a085718af743c8ae90c03d758
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,4-128,30)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_660f984a085718af743c8ae90c03d758 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_660f984a085718af743c8ae90c03d758 @u0))))
    :qid haseqTm_refine_660f984a085718af743c8ae90c03d758))
  :named haseqTm_refine_660f984a085718af743c8ae90c03d758))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt i l1) ==
;   FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt i l2) /\
;   (forall (pure_result: Prims.unit).
;       FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt j l1) ==
;       FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt j l2) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (j == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(j = 0) ==>
;         (forall (b: Prims.int).
;             j == b ==>
;             Cons? l1 /\
;             (forall (any_result: Prims.list t).
;                 l1 == any_result ==>
;                 (forall (any_result: Prims.list t).
;                     FStar.List.Tot.Base.tl l1 == any_result ==>
;                     Cons? l2 /\
;                     (forall (any_result: Prims.list t).
;                         l2 == any_result ==>
;                         (forall (any_result: Prims.list t).
;                             FStar.List.Tot.Base.tl l2 == any_result ==>
;                             i - 1 >= 0 /\
;                             (i - 1 <= FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l1)) /\
;                             (i - 1 <= FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l2)) /\
;                             (forall (return_val:
;                                 i:
;                                 Prims.nat
;                                   { i <= FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l1) /\
;                                     i <= FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l2) }).
;                                 return_val == i - 1 ==>
;                                 j - 1 >= 0 /\ j - 1 <= i - 1 /\
;                                 (FStar.List.Tot.Base.tl l1 << l1 \/
;                                   FStar.List.Tot.Base.tl l1 === l1 /\
;                                   (FStar.List.Tot.Base.tl l2 << l2 \/
;                                     FStar.List.Tot.Base.tl l2 === l2 /\
;                                     (i - 1 << i \/ i - 1 === i /\ j - 1 << j))) /\
;                                 (forall (return_val:
;                                     j:
;                                     (j: Prims.nat{j <= i - 1})
;                                       { FStar.List.Tot.Base.tl l1 << l1 \/
;                                         FStar.List.Tot.Base.tl l1 === l1 /\
;                                         (FStar.List.Tot.Base.tl l2 << l2 \/
;                                           FStar.List.Tot.Base.tl l2 === l2 /\
;                                           (i - 1 << i \/ i - 1 === i /\ j << j)) }).
;                                     return_val == j - 1 ==>
;                                     FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (i - 1)
;                                           (FStar.List.Tot.Base.tl l1)) ==
;                                     FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (i - 1)
;                                           (FStar.List.Tot.Base.tl l2)) /\
;                                     (forall (pure_result: Prims.unit).
;                                         FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (j -
;                                                 1)
;                                               (FStar.List.Tot.Base.tl l1)) ==
;                                         FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (j -
;                                                 1)
;                                               (FStar.List.Tot.Base.tl l2)) ==>
;                                         k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_shorten_left’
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
   ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(125,2-128,58)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.List.Pure.Properties.fst(123,14-123,56); use=FStar.List.Pure.Properties.fst(125,2-128,58)
       (=
        (FStar.Pervasives.Native.fst
         uu___800
         uu___800
         (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
         (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
         (FStar.List.Tot.Base.splitAt
          uu___800
          x_ef18e817264a67658a10d082da8bbb40_1
          x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
          x_36197d8fe849d7a200f5b61be8a869f4_2))
        (FStar.Pervasives.Native.fst
         uu___800
         uu___800
         (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
         (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
         (FStar.List.Tot.Base.splitAt
          uu___800
          x_ef18e817264a67658a10d082da8bbb40_1
          x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
          x_36197d8fe849d7a200f5b61be8a869f4_3)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(125,2-128,58)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Pure.Properties.fst(124,13-124,55); use=FStar.List.Pure.Properties.fst(125,2-128,58)
           (or
            label_2
            ;; def=FStar.List.Pure.Properties.fst(124,13-124,55); use=FStar.List.Pure.Properties.fst(125,2-128,58)
            (=
             (FStar.Pervasives.Native.fst
              uu___800
              uu___800
              (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
              (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
              (FStar.List.Tot.Base.splitAt
               uu___800
               x_ef18e817264a67658a10d082da8bbb40_1
               x_9d3e80ab53ae5c33090e096852fed2bc_5
               x_36197d8fe849d7a200f5b61be8a869f4_2))
             (FStar.Pervasives.Native.fst
              uu___800
              uu___800
              (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
              (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
              (FStar.List.Tot.Base.splitAt
               uu___800
               x_ef18e817264a67658a10d082da8bbb40_1
               x_9d3e80ab53ae5c33090e096852fed2bc_5
               x_36197d8fe849d7a200f5b61be8a869f4_3)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(125,2-128,58)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(125,2-128,58)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(125,2-128,58)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(125,2-128,58)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(125,2-128,58)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(125,2-128,58)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(125,2-128,58)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(125,2-128,58)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(125,2-128,58)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(125,2-128,58)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(125,2-128,58)
         (and
          (implies
           ;; def=FStar.List.Pure.Properties.fst(121,72-126,5); use=FStar.List.Pure.Properties.fst(125,8-126,5)
           (= x_9d3e80ab53ae5c33090e096852fed2bc_5 (BoxInt 0))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(125,2-128,58)
           (not
            ;; def=FStar.List.Pure.Properties.fst(121,72-126,5); use=FStar.List.Pure.Properties.fst(125,8-126,5)
            (= x_9d3e80ab53ae5c33090e096852fed2bc_5 (BoxInt 0)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(125,2-128,58)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.List.Pure.Properties.fst(121,72-127,5); use=FStar.List.Pure.Properties.fst(125,8-127,5)
               (= x_9d3e80ab53ae5c33090e096852fed2bc_5 @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(125,2-128,58)
              (and
               ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(128,35-128,37)
               (or
                label_3
                ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(128,35-128,37)
                (BoxBool_proj_0
                 (Prims.uu___is_Cons
                  uu___800
                  x_ef18e817264a67658a10d082da8bbb40_1
                  x_36197d8fe849d7a200f5b61be8a869f4_2)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1))
                   ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                   (= x_36197d8fe849d7a200f5b61be8a869f4_2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1))
                      ;; def=FStar.List.Pure.Properties.fst(121,15-128,38); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                      (=
                       (FStar.List.Tot.Base.tl
                        uu___800
                        x_ef18e817264a67658a10d082da8bbb40_1
                        x_36197d8fe849d7a200f5b61be8a869f4_2)
                       @x4))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                     (and
                      ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(128,43-128,45)
                      (or
                       label_4
                       ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(128,43-128,45)
                       (BoxBool_proj_0
                        (Prims.uu___is_Cons
                         uu___800
                         x_ef18e817264a67658a10d082da8bbb40_1
                         x_36197d8fe849d7a200f5b61be8a869f4_3)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1))
                          ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                          (= x_36197d8fe849d7a200f5b61be8a869f4_3 @x5))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1))
                             ;; def=FStar.List.Pure.Properties.fst(121,18-128,46); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                             (=
                              (FStar.List.Tot.Base.tl
                               uu___800
                               x_ef18e817264a67658a10d082da8bbb40_1
                               x_36197d8fe849d7a200f5b61be8a869f4_3)
                              @x6))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(128,47-128,52)
                             (or
                              label_5
                              ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(128,47-128,52)
                              (>=
                               (BoxInt_proj_0
                                (Prims.op_Subtraction
                                 x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                 (BoxInt 1)))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(128,47-128,52)
                             (or
                              label_6
                              ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(128,47-128,52)
                              (<=
                               (BoxInt_proj_0
                                (Prims.op_Subtraction
                                 x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                 (BoxInt 1)))
                               (BoxInt_proj_0
                                (FStar.List.Tot.Base.length
                                 uu___800
                                 x_ef18e817264a67658a10d082da8bbb40_1
                                 (FStar.List.Tot.Base.tl
                                  uu___800
                                  x_ef18e817264a67658a10d082da8bbb40_1
                                  x_36197d8fe849d7a200f5b61be8a869f4_2)))))
                             ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(128,47-128,52)
                             (or
                              label_7
                              ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(128,47-128,52)
                              (<=
                               (BoxInt_proj_0
                                (Prims.op_Subtraction
                                 x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                 (BoxInt 1)))
                               (BoxInt_proj_0
                                (FStar.List.Tot.Base.length
                                 uu___800
                                 x_ef18e817264a67658a10d082da8bbb40_1
                                 (FStar.List.Tot.Base.tl
                                  uu___800
                                  x_ef18e817264a67658a10d082da8bbb40_1
                                  x_36197d8fe849d7a200f5b61be8a869f4_3)))))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 (Tm_refine_1507283ac584730c758d71e393f38a33 uu___800))
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                                 (=
                                  @x7
                                  (Prims.op_Subtraction
                                   x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                   (BoxInt 1))))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                                (and
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                 (or
                                  label_8
                                  ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                  (>=
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_9d3e80ab53ae5c33090e096852fed2bc_5
                                     (BoxInt 1)))
                                   (BoxInt_proj_0 (BoxInt 0))))
                                 ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                 (or
                                  label_9
                                  ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                  (<=
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_9d3e80ab53ae5c33090e096852fed2bc_5
                                     (BoxInt 1)))
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                     (BoxInt 1)))))
                                 ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                 (or
                                  label_10
                                  ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                  (Valid
                                   ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                   (Prims.precedes
                                    uu___800
                                    uu___800
                                    (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                    (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                    (FStar.List.Tot.Base.tl
                                     uu___800
                                     x_ef18e817264a67658a10d082da8bbb40_1
                                     x_36197d8fe849d7a200f5b61be8a869f4_2)
                                    x_36197d8fe849d7a200f5b61be8a869f4_2))
                                  ;; def=FStar.List.Pure.Properties.fst(121,15-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                  (and
                                   ;; def=FStar.List.Pure.Properties.fst(121,15-121,17); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                   (Valid
                                    ;; def=FStar.List.Pure.Properties.fst(121,15-121,17); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                    (Prims.op_Equals_Equals_Equals
                                     uu___800
                                     (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                     (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                     (FStar.List.Tot.Base.tl
                                      uu___800
                                      x_ef18e817264a67658a10d082da8bbb40_1
                                      x_36197d8fe849d7a200f5b61be8a869f4_2)
                                     x_36197d8fe849d7a200f5b61be8a869f4_2))
                                   ;; def=FStar.List.Pure.Properties.fst(121,18-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                   (or
                                    ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                    (Valid
                                     ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                     (Prims.precedes
                                      uu___800
                                      uu___800
                                      (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                      (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                      (FStar.List.Tot.Base.tl
                                       uu___800
                                       x_ef18e817264a67658a10d082da8bbb40_1
                                       x_36197d8fe849d7a200f5b61be8a869f4_3)
                                      x_36197d8fe849d7a200f5b61be8a869f4_3))
                                    ;; def=FStar.List.Pure.Properties.fst(121,18-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                    (and
                                     ;; def=FStar.List.Pure.Properties.fst(121,18-121,20); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                     (Valid
                                      ;; def=FStar.List.Pure.Properties.fst(121,18-121,20); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                      (Prims.op_Equals_Equals_Equals
                                       uu___800
                                       (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                       (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                       (FStar.List.Tot.Base.tl
                                        uu___800
                                        x_ef18e817264a67658a10d082da8bbb40_1
                                        x_36197d8fe849d7a200f5b61be8a869f4_3)
                                       x_36197d8fe849d7a200f5b61be8a869f4_3))
                                     ;; def=FStar.List.Pure.Properties.fst(121,30-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                     (or
                                      ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                      (Valid
                                       ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                       (Prims.precedes
                                        U_zero
                                        U_zero
                                        Prims.nat
                                        Prims.nat
                                        (Prims.op_Subtraction
                                         x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                         (BoxInt 1))
                                        x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4))
                                      ;; def=FStar.List.Pure.Properties.fst(121,30-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                      (and
                                       ;; def=FStar.List.Pure.Properties.fst(121,30-121,31); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                       (Valid
                                        ;; def=FStar.List.Pure.Properties.fst(121,30-121,31); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                        (Prims.op_Equals_Equals_Equals
                                         U_zero
                                         Prims.nat
                                         Prims.nat
                                         (Prims.op_Subtraction
                                          x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                          (BoxInt 1))
                                         x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4))
                                       ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                       (Valid
                                        ;; def=FStar.List.Pure.Properties.fst(125,2-128,58); use=FStar.List.Pure.Properties.fst(128,53-128,58)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         Prims.nat
                                         Prims.nat
                                         (Prims.op_Subtraction
                                          x_9d3e80ab53ae5c33090e096852fed2bc_5
                                          (BoxInt 1))
                                         x_9d3e80ab53ae5c33090e096852fed2bc_5))))))))
                                 ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x8
                                      (Tm_refine_660f984a085718af743c8ae90c03d758 uu___800))
                                     ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(125,2-128,58)
                                     (=
                                      @x8
                                      (Prims.op_Subtraction
                                       x_9d3e80ab53ae5c33090e096852fed2bc_5
                                       (BoxInt 1))))
                                    ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                    (and
                                     ;; def=FStar.List.Pure.Properties.fst(123,14-123,56); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                     (or
                                      label_11
                                      ;; def=FStar.List.Pure.Properties.fst(123,14-123,56); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                      (=
                                       (FStar.Pervasives.Native.fst
                                        uu___800
                                        uu___800
                                        (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                        (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                        (FStar.List.Tot.Base.splitAt
                                         uu___800
                                         x_ef18e817264a67658a10d082da8bbb40_1
                                         (Prims.op_Subtraction
                                          x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                          (BoxInt 1))
                                         (FStar.List.Tot.Base.tl
                                          uu___800
                                          x_ef18e817264a67658a10d082da8bbb40_1
                                          x_36197d8fe849d7a200f5b61be8a869f4_2)))
                                       (FStar.Pervasives.Native.fst
                                        uu___800
                                        uu___800
                                        (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                        (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                        (FStar.List.Tot.Base.splitAt
                                         uu___800
                                         x_ef18e817264a67658a10d082da8bbb40_1
                                         (Prims.op_Subtraction
                                          x_6a1ffd9cb2f5c910bca4e54abd1bda4f_4
                                          (BoxInt 1))
                                         (FStar.List.Tot.Base.tl
                                          uu___800
                                          x_ef18e817264a67658a10d082da8bbb40_1
                                          x_36197d8fe849d7a200f5b61be8a869f4_3)))))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType @x9 Prims.unit)
                                         ;; def=FStar.List.Pure.Properties.fst(124,13-124,55); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                         (=
                                          (FStar.Pervasives.Native.fst
                                           uu___800
                                           uu___800
                                           (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                           (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                           (FStar.List.Tot.Base.splitAt
                                            uu___800
                                            x_ef18e817264a67658a10d082da8bbb40_1
                                            (Prims.op_Subtraction
                                             x_9d3e80ab53ae5c33090e096852fed2bc_5
                                             (BoxInt 1))
                                            (FStar.List.Tot.Base.tl
                                             uu___800
                                             x_ef18e817264a67658a10d082da8bbb40_1
                                             x_36197d8fe849d7a200f5b61be8a869f4_2)))
                                          (FStar.Pervasives.Native.fst
                                           uu___800
                                           uu___800
                                           (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                           (Prims.list uu___800 x_ef18e817264a67658a10d082da8bbb40_1)
                                           (FStar.List.Tot.Base.splitAt
                                            uu___800
                                            x_ef18e817264a67658a10d082da8bbb40_1
                                            (Prims.op_Subtraction
                                             x_9d3e80ab53ae5c33090e096852fed2bc_5
                                             (BoxInt 1))
                                            (FStar.List.Tot.Base.tl
                                             uu___800
                                             x_ef18e817264a67658a10d082da8bbb40_1
                                             x_36197d8fe849d7a200f5b61be8a869f4_3)))))
                                        ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(128,4-128,30)
                                         (ApplyTT @x1 @x9)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10))))
                           :qid @query.9)))
                        :qid @query.8))))
                    :qid @query.7)))
                 :qid @query.6))))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_shorten_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___884 () Universe)
; t : Type (Type)
(declare-fun x_5688db8eedd539972444955785fb39e4_1 () Term)
; binder_x_5688db8eedd539972444955785fb39e4_1
;;; Fact-ids: 
(assert
 (! (HasType x_5688db8eedd539972444955785fb39e4_1 (Tm_type uu___884))
  :named binder_x_5688db8eedd539972444955785fb39e4_1))
; i : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list t (Prims.list t)
(declare-fun x_89142594eb4f6d761cdd5e2137a4922b_3 () Term)
; binder_x_89142594eb4f6d761cdd5e2137a4922b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_89142594eb4f6d761cdd5e2137a4922b_3
   (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1))
  :named binder_x_89142594eb4f6d761cdd5e2137a4922b_3))
; j : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_4 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_4 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.List.Pure.Properties.lemma_splitAt_reindex_left
 (Universe Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_reindex_left@tok (Universe) Term)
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
(declare-fun Tm_refine_7b453518ae6a822a83aaba6de2193600 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(134,14-134,36); use=FStar.List.Pure.Properties.fst(139,2-141,58)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_7b453518ae6a822a83aaba6de2193600 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b453518ae6a822a83aaba6de2193600 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b453518ae6a822a83aaba6de2193600))
  :named refinement_kinding_Tm_refine_7b453518ae6a822a83aaba6de2193600))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(134,14-134,36); use=FStar.List.Pure.Properties.fst(139,2-141,58)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b453518ae6a822a83aaba6de2193600 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.List.Pure.Properties.fst(134,14-134,27); use=FStar.List.Pure.Properties.fst(139,2-141,58)
      (<=
       (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_5688db8eedd539972444955785fb39e4_1
         x_89142594eb4f6d761cdd5e2137a4922b_3)))
      ;; def=FStar.List.Pure.Properties.fst(134,31-134,36); use=FStar.List.Pure.Properties.fst(139,2-141,58)
      (<
       (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
       (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b453518ae6a822a83aaba6de2193600 @u2)))
    :qid refinement_interpretation_Tm_refine_7b453518ae6a822a83aaba6de2193600))
  :named refinement_interpretation_Tm_refine_7b453518ae6a822a83aaba6de2193600))
; haseq for Tm_refine_7b453518ae6a822a83aaba6de2193600
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(134,14-134,36); use=FStar.List.Pure.Properties.fst(139,2-141,58)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b453518ae6a822a83aaba6de2193600 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b453518ae6a822a83aaba6de2193600 @u0))))
    :qid haseqTm_refine_7b453518ae6a822a83aaba6de2193600))
  :named haseqTm_refine_7b453518ae6a822a83aaba6de2193600))
(declare-fun Tm_refine_31de9acd2750c73864380ad76a06a5e4 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_31de9acd2750c73864380ad76a06a5e4 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_31de9acd2750c73864380ad76a06a5e4 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_31de9acd2750c73864380ad76a06a5e4))
  :named refinement_kinding_Tm_refine_31de9acd2750c73864380ad76a06a5e4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_31de9acd2750c73864380ad76a06a5e4 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
      ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
      (or
       ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
        (Prims.precedes
         U_zero
         U_zero
         Prims.nat
         Prims.nat
         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
         x_bb4e1c9af0265270f8e7a5f250f730e2_2))
       ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
       (and
        ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(141,9-141,35)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(141,9-141,35)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
          x_bb4e1c9af0265270f8e7a5f250f730e2_2))
        ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
        (or
         ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
         (Valid
          ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
          (Prims.precedes
           @u2
           @u2
           (Prims.list @u2 x_5688db8eedd539972444955785fb39e4_1)
           (Prims.list @u2 x_5688db8eedd539972444955785fb39e4_1)
           (FStar.List.Tot.Base.tl
            @u2
            x_5688db8eedd539972444955785fb39e4_1
            x_89142594eb4f6d761cdd5e2137a4922b_3)
           x_89142594eb4f6d761cdd5e2137a4922b_3))
         ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
         (and
          ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(141,9-141,35)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(141,9-141,35)
           (Prims.op_Equals_Equals_Equals
            @u2
            (Prims.list @u2 x_5688db8eedd539972444955785fb39e4_1)
            (Prims.list @u2 x_5688db8eedd539972444955785fb39e4_1)
            (FStar.List.Tot.Base.tl
             @u2
             x_5688db8eedd539972444955785fb39e4_1
             x_89142594eb4f6d761cdd5e2137a4922b_3)
            x_89142594eb4f6d761cdd5e2137a4922b_3))
          ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
           (Prims.precedes
            U_zero
            U_zero
            Prims.nat
            Prims.nat
            @x1
            x_bb4e1c9af0265270f8e7a5f250f730e2_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_31de9acd2750c73864380ad76a06a5e4 @u2)))
    :qid refinement_interpretation_Tm_refine_31de9acd2750c73864380ad76a06a5e4))
  :named refinement_interpretation_Tm_refine_31de9acd2750c73864380ad76a06a5e4))
; haseq for Tm_refine_31de9acd2750c73864380ad76a06a5e4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,9-141,35)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_31de9acd2750c73864380ad76a06a5e4 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_31de9acd2750c73864380ad76a06a5e4 @u0))))
    :qid haseqTm_refine_31de9acd2750c73864380ad76a06a5e4))
  :named haseqTm_refine_31de9acd2750c73864380ad76a06a5e4))
; Encoding query formula : (forall (_: Prims.squash (i <= FStar.List.Tot.Base.length l /\ j < i)).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list t & Prims.list t).
;       FStar.List.Tot.Base.splitAt i l == b ==>
;       (forall (b: Prims.list t) (b: Prims.list t).
;           b == (b, b) ==>
;           (forall (pure_result: Prims.unit).
;               (let l_1, l_2 = FStar.List.Tot.Base.splitAt i l in
;                 (match FStar.List.Tot.Base.length l < i with
;                   | true ->
;                     FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                     FStar.List.Tot.Base.length l_2 == 0
;                   | _ ->
;                     FStar.List.Tot.Base.length l_1 == i /\
;                     FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - i)
;                 <:
;                 Prims.prop) ==>
;               j < FStar.List.Tot.Base.length b ==>
;               j < FStar.List.Tot.Base.length b /\
;               (forall (any_result: Prims.nat).
;                   j == any_result ==>
;                   (forall (any_result: t).
;                       FStar.List.Tot.Base.index b j == any_result ==>
;                       j < FStar.List.Tot.Base.length l))))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     i <= FStar.List.Tot.Base.length l /\ j < i /\
;     (forall (pure_result: Prims.unit).
;         (let left, _ = FStar.List.Tot.Base.splitAt i l in
;           j < FStar.List.Tot.Base.length left /\
;           FStar.List.Tot.Base.index left j == FStar.List.Tot.Base.index l j) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (forall (b: Prims.int). (i, j) == (1, b) ==> (forall (any_result: Prims.unit). k any_result)
;         ) /\
;         (~((i, j)._1 = 1) ==>
;           (forall (b: Prims.int).
;               (i, j) == (b, 0) ==> (forall (any_result: Prims.unit). k any_result)) /\
;           (~((i, j)._2 = 0) ==>
;             (forall (b: Prims.int & Prims.int).
;                 (i, j) == b ==>
;                 i - 1 >= 0 /\
;                 (forall (return_val: Prims.nat).
;                     return_val == i - 1 ==>
;                     Cons? l /\
;                     (forall (any_result: Prims.list t).
;                         l == any_result ==>
;                         (forall (any_result: Prims.list t).
;                             FStar.List.Tot.Base.tl l == any_result ==>
;                             j - 1 >= 0 /\
;                             (i - 1 << i \/
;                               i - 1 === i /\
;                               (FStar.List.Tot.Base.tl l << l \/
;                                 FStar.List.Tot.Base.tl l === l /\ j - 1 << j)) /\
;                             (forall (return_val:
;                                 j:
;                                 Prims.nat
;                                   { i - 1 << i \/
;                                     i - 1 === i /\
;                                     (FStar.List.Tot.Base.tl l << l \/
;                                       FStar.List.Tot.Base.tl l === l /\ j << j) }).
;                                 return_val == j - 1 ==>
;                                 i - 1 <= FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                                 j - 1 < i - 1 /\
;                                 (forall (pure_result: Prims.unit).
;                                     (let left, _ =
;                                         FStar.List.Tot.Base.splitAt (i - 1)
;                                           (FStar.List.Tot.Base.tl l)
;                                       in
;                                       j - 1 < FStar.List.Tot.Base.length left /\
;                                       FStar.List.Tot.Base.index left (j - 1) ==
;                                       FStar.List.Tot.Base.index (FStar.List.Tot.Base.tl l) (j - 1)) ==>
;                                     k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_reindex_left’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Tm_refine_7b453518ae6a822a83aaba6de2193600 uu___884))
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple2
             uu___884
             uu___884
             (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
             (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)))
           ;; def=FStar.List.Pure.Properties.fst(136,12-136,37); use=FStar.List.Pure.Properties.fst(139,2-141,58)
           (=
            (FStar.List.Tot.Base.splitAt
             uu___884
             x_5688db8eedd539972444955785fb39e4_1
             x_bb4e1c9af0265270f8e7a5f250f730e2_2
             x_89142594eb4f6d761cdd5e2137a4922b_3)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1))
                 ;; def=FStar.List.Pure.Properties.fst(136,12-136,23); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                 (=
                  @x1
                  (FStar.Pervasives.Native.Mktuple2
                   uu___884
                   uu___884
                   (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
                   (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
                   @x2
                   @x3)))
                ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    (let
                      ((@lb5
                        (FStar.List.Tot.Base.splitAt
                         uu___884
                         x_5688db8eedd539972444955785fb39e4_1
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                         x_89142594eb4f6d761cdd5e2137a4922b_3)))
                     (let
                       ((@lb6
                         (Prims.op_LessThan
                          (FStar.List.Tot.Base.length
                           uu___884
                           x_5688db8eedd539972444955785fb39e4_1
                           x_89142594eb4f6d761cdd5e2137a4922b_3)
                          x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
                      (ite
                       (= @lb6 (BoxBool true))
                       ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___884
                          x_5688db8eedd539972444955785fb39e4_1
                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                         (FStar.List.Tot.Base.length
                          uu___884
                          x_5688db8eedd539972444955785fb39e4_1
                          x_89142594eb4f6d761cdd5e2137a4922b_3))
                        ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___884
                          x_5688db8eedd539972444955785fb39e4_1
                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                         (BoxInt 0)))
                       ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___884
                          x_5688db8eedd539972444955785fb39e4_1
                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2)
                        ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___884
                          x_5688db8eedd539972444955785fb39e4_1
                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                         (Prims.op_Subtraction
                          (FStar.List.Tot.Base.length
                           uu___884
                           x_5688db8eedd539972444955785fb39e4_1
                           x_89142594eb4f6d761cdd5e2137a4922b_3)
                          x_bb4e1c9af0265270f8e7a5f250f730e2_2))))))
                    ;; def=FStar.List.Pure.Properties.fst(138,8-138,23); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                    (<
                     (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length uu___884 x_5688db8eedd539972444955785fb39e4_1 @x2))))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(132,65-132,66)
                    (or
                     label_1
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                     (<
                      (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                      (BoxInt_proj_0
                       (FStar.List.Tot.Base.length uu___884 x_5688db8eedd539972444955785fb39e4_1 @x2))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.nat)
                        ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                        (= x_bb4e1c9af0265270f8e7a5f250f730e2_4 @x5))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 x_5688db8eedd539972444955785fb39e4_1)
                           ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                           (=
                            (FStar.List.Tot.Base.index
                             uu___884
                             x_5688db8eedd539972444955785fb39e4_1
                             @x2
                             x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                            @x6))
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(132,65-132,66)
                          (or
                           label_2
                           ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                           (<
                            (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                            (BoxInt_proj_0
                             (FStar.List.Tot.Base.length
                              uu___884
                              x_5688db8eedd539972444955785fb39e4_1
                              x_89142594eb4f6d761cdd5e2137a4922b_3)))))
                         :qid @query.6)))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.List.Pure.Properties.fst(134,14-134,27); use=FStar.List.Pure.Properties.fst(139,2-141,58)
        (<=
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___884
           x_5688db8eedd539972444955785fb39e4_1
           x_89142594eb4f6d761cdd5e2137a4922b_3)))
        ;; def=FStar.List.Pure.Properties.fst(134,31-134,36); use=FStar.List.Pure.Properties.fst(139,2-141,58)
        (<
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(139,2-141,58)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_3 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.splitAt
                 uu___884
                 x_5688db8eedd539972444955785fb39e4_1
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_89142594eb4f6d761cdd5e2137a4922b_3)))
             ;; def=FStar.List.Pure.Properties.fst(138,8-138,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
             (and
              ;; def=FStar.List.Pure.Properties.fst(138,8-138,23); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (or
               label_4
               ;; def=FStar.List.Pure.Properties.fst(138,8-138,23); use=FStar.List.Pure.Properties.fst(139,2-141,58)
               (<
                (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___884
                  x_5688db8eedd539972444955785fb39e4_1
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb2)))))
              ;; def=FStar.List.Pure.Properties.fst(138,27-138,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (or
               label_5
               ;; def=FStar.List.Pure.Properties.fst(138,27-138,52); use=FStar.List.Pure.Properties.fst(139,2-141,58)
               (=
                (FStar.List.Tot.Base.index
                 uu___884
                 x_5688db8eedd539972444955785fb39e4_1
                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2)
                 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                (FStar.List.Tot.Base.index
                 uu___884
                 x_5688db8eedd539972444955785fb39e4_1
                 x_89142594eb4f6d761cdd5e2137a4922b_3
                 x_bb4e1c9af0265270f8e7a5f250f730e2_4))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(139,2-141,58)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(139,2-141,58)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(139,2-141,58)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(139,2-141,58)
             (ApplyTT @x0 @x1)))
          :qid @query.8)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(139,2-141,58)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(139,2-141,58)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(139,2-141,58)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(139,2-141,58)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.10)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(139,2-141,58)
          (and
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.List.Pure.Properties.fst(139,8-140,8); use=FStar.List.Pure.Properties.fst(139,8-140,8)
               (=
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 Prims.int
                 Prims.int
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                (FStar.Pervasives.Native.Mktuple2 U_zero U_zero Prims.int Prims.int (BoxInt 1) @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                  (ApplyTT @x1 @x3)))
                :qid @query.12)))
             :qid @query.11))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(139,2-141,58)
            (not
             ;; def=FStar.List.Pure.Properties.fst(140,4-140,8); use=FStar.List.Pure.Properties.fst(140,4-140,8)
             (=
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               Prims.int
               Prims.int
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                Prims.int
                Prims.int
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_bb4e1c9af0265270f8e7a5f250f730e2_4))
              (BoxInt 1)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(139,2-141,58)
            (and
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 Prims.int)
                 ;; def=FStar.List.Pure.Properties.fst(139,8-140,15); use=FStar.List.Pure.Properties.fst(139,8-140,15)
                 (=
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   Prims.int
                   Prims.int
                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                   x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                  (FStar.Pervasives.Native.Mktuple2 U_zero U_zero Prims.int Prims.int @x2 (BoxInt 0))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 Prims.unit)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                    (ApplyTT @x1 @x3)))
                  :qid @query.14)))
               :qid @query.13))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (not
               ;; def=FStar.List.Pure.Properties.fst(140,11-140,15); use=FStar.List.Pure.Properties.fst(140,11-140,15)
               (=
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 U_zero
                 Prims.int
                 Prims.int
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  Prims.int
                  Prims.int
                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                  x_bb4e1c9af0265270f8e7a5f250f730e2_4))
                (BoxInt 0)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(139,2-141,58)
              (forall ((@x2 Term))
               (! (implies
                 (and
                  (HasType @x2 (FStar.Pervasives.Native.tuple2 U_zero U_zero Prims.int Prims.int))
                  ;; def=FStar.List.Pure.Properties.fst(139,8-141,5); use=FStar.List.Pure.Properties.fst(139,8-141,5)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    U_zero
                    Prims.int
                    Prims.int
                    x_bb4e1c9af0265270f8e7a5f250f730e2_2
                    x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                   @x2))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(141,36-141,43)
                  (or
                   label_6
                   ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(141,36-141,43)
                   (>=
                    (BoxInt_proj_0
                     (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                    (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                  (forall ((@x3 Term))
                   (! (implies
                     (and
                      (HasType @x3 Prims.nat)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                      (= @x3 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                     (and
                      ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(141,48-141,49)
                      (or
                       label_7
                       ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(141,48-141,49)
                       (BoxBool_proj_0
                        (Prims.uu___is_Cons
                         uu___884
                         x_5688db8eedd539972444955785fb39e4_1
                         x_89142594eb4f6d761cdd5e2137a4922b_3)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                      (forall ((@x4 Term))
                       (! (implies
                         (and
                          (HasType @x4 (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1))
                          ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                          (= x_89142594eb4f6d761cdd5e2137a4922b_3 @x4))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                         (forall ((@x5 Term))
                          (! (implies
                            (and
                             (HasType @x5 (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1))
                             ;; def=FStar.List.Pure.Properties.fst(132,54-141,50); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                             (=
                              (FStar.List.Tot.Base.tl
                               uu___884
                               x_5688db8eedd539972444955785fb39e4_1
                               x_89142594eb4f6d761cdd5e2137a4922b_3)
                              @x5))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                             (or
                              label_8
                              ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                              (>=
                               (BoxInt_proj_0
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                 (BoxInt 1)))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                             (or
                              label_9
                              ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                              (Valid
                               ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                               (Prims.precedes
                                U_zero
                                U_zero
                                Prims.nat
                                Prims.nat
                                (Prims.op_Subtraction
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                 (BoxInt 1))
                                x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                              ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                              (and
                               ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                               (Valid
                                ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                (Prims.op_Equals_Equals_Equals
                                 U_zero
                                 Prims.nat
                                 Prims.nat
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                  (BoxInt 1))
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                               ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                               (or
                                ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                (Valid
                                 ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                 (Prims.precedes
                                  uu___884
                                  uu___884
                                  (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
                                  (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
                                  (FStar.List.Tot.Base.tl
                                   uu___884
                                   x_5688db8eedd539972444955785fb39e4_1
                                   x_89142594eb4f6d761cdd5e2137a4922b_3)
                                  x_89142594eb4f6d761cdd5e2137a4922b_3))
                                ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                (and
                                 ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                 (Valid
                                  ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                  (Prims.op_Equals_Equals_Equals
                                   uu___884
                                   (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
                                   (Prims.list uu___884 x_5688db8eedd539972444955785fb39e4_1)
                                   (FStar.List.Tot.Base.tl
                                    uu___884
                                    x_5688db8eedd539972444955785fb39e4_1
                                    x_89142594eb4f6d761cdd5e2137a4922b_3)
                                   x_89142594eb4f6d761cdd5e2137a4922b_3))
                                 ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                 (Valid
                                  ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(141,51-141,58)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   Prims.nat
                                   Prims.nat
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                    (BoxInt 1))
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_4))))))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                             (forall ((@x6 Term))
                              (! (implies
                                (and
                                 (HasType @x6 (Tm_refine_31de9acd2750c73864380ad76a06a5e4 uu___884))
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(139,2-141,58)
                                 (=
                                  @x6
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                   (BoxInt 1))))
                                ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                (and
                                 ;; def=FStar.List.Pure.Properties.fst(134,14-134,27); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                 (or
                                  label_10
                                  ;; def=FStar.List.Pure.Properties.fst(134,14-134,27); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                  (<=
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                     (BoxInt 1)))
                                   (BoxInt_proj_0
                                    (FStar.List.Tot.Base.length
                                     uu___884
                                     x_5688db8eedd539972444955785fb39e4_1
                                     (FStar.List.Tot.Base.tl
                                      uu___884
                                      x_5688db8eedd539972444955785fb39e4_1
                                      x_89142594eb4f6d761cdd5e2137a4922b_3)))))
                                 ;; def=FStar.List.Pure.Properties.fst(134,31-134,36); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                 (or
                                  label_11
                                  ;; def=FStar.List.Pure.Properties.fst(134,31-134,36); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                  (<
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                     (BoxInt 1)))
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                     (BoxInt 1)))))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                 (forall ((@x7 Term))
                                  (! (implies
                                    (and
                                     (HasType @x7 Prims.unit)
                                     (let
                                       ((@lb8
                                         (FStar.List.Tot.Base.splitAt
                                          uu___884
                                          x_5688db8eedd539972444955785fb39e4_1
                                          (Prims.op_Subtraction
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                           (BoxInt 1))
                                          (FStar.List.Tot.Base.tl
                                           uu___884
                                           x_5688db8eedd539972444955785fb39e4_1
                                           x_89142594eb4f6d761cdd5e2137a4922b_3))))
                                      ;; def=FStar.List.Pure.Properties.fst(138,8-138,52); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                      (and
                                       ;; def=FStar.List.Pure.Properties.fst(138,8-138,23); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                       (<
                                        (BoxInt_proj_0
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                          (BoxInt 1)))
                                        (BoxInt_proj_0
                                         (FStar.List.Tot.Base.length
                                          uu___884
                                          x_5688db8eedd539972444955785fb39e4_1
                                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb8))))
                                       ;; def=FStar.List.Pure.Properties.fst(138,27-138,52); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                       (=
                                        (FStar.List.Tot.Base.index
                                         uu___884
                                         x_5688db8eedd539972444955785fb39e4_1
                                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                          (BoxInt 1)))
                                        (FStar.List.Tot.Base.index
                                         uu___884
                                         x_5688db8eedd539972444955785fb39e4_1
                                         (FStar.List.Tot.Base.tl
                                          uu___884
                                          x_5688db8eedd539972444955785fb39e4_1
                                          x_89142594eb4f6d761cdd5e2137a4922b_3)
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                          (BoxInt 1)))))))
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(141,9-141,35)
                                     (ApplyTT @x1 @x7)))
                                   :qid @query.20))))
                               :qid @query.19))))
                           :qid @query.18)))
                        :qid @query.17))))
                    :qid @query.16))))
                :qid @query.15)))))))
         :qid @query.9)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_reindex_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___884 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun
 Tm_refine_58be3c3bab24d5054ceb9d54a3827217
 (Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(132,46-141,58)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
  :named refinement_kinding_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(132,46-141,58)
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
      (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(132,46-141,58)
      ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(132,46-141,58)
      (or
       ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x4))
       ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(132,46-141,58)
       (and
        ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(132,46-132,47)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(132,46-132,47)
         (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x3 @x4))
        ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(132,54-141,58)
        (or
         ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
         (Valid
          ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
          (Prims.precedes @u2 @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x6) @x7 @x8))
         ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(132,54-141,58)
         (and
          ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(132,54-132,55)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(132,54-132,55)
           (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x6) @x7 @x8))
          ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(139,2-141,58)
           (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x9))))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
  :named refinement_interpretation_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
; haseq for Tm_refine_58be3c3bab24d5054ceb9d54a3827217
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(132,46-141,58)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_58be3c3bab24d5054ceb9d54a3827217))
  :named haseqTm_refine_58be3c3bab24d5054ceb9d54a3827217))
(declare-fun Tm_refine_9537951f85701edf07a71c0b38e279a5 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(134,14-134,36); use=FStar.List.Pure.Properties.fst(133,2-133,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9537951f85701edf07a71c0b38e279a5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9537951f85701edf07a71c0b38e279a5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9537951f85701edf07a71c0b38e279a5))
  :named refinement_kinding_Tm_refine_9537951f85701edf07a71c0b38e279a5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(134,14-134,36); use=FStar.List.Pure.Properties.fst(133,2-133,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9537951f85701edf07a71c0b38e279a5 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.List.Pure.Properties.fst(134,14-134,27); use=FStar.List.Pure.Properties.fst(133,2-133,7)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x4 @x5)))
      ;; def=FStar.List.Pure.Properties.fst(134,31-134,36); use=FStar.List.Pure.Properties.fst(133,2-133,7)
      (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x3))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9537951f85701edf07a71c0b38e279a5 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9537951f85701edf07a71c0b38e279a5))
  :named refinement_interpretation_Tm_refine_9537951f85701edf07a71c0b38e279a5))
; haseq for Tm_refine_9537951f85701edf07a71c0b38e279a5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(134,14-134,36); use=FStar.List.Pure.Properties.fst(133,2-133,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9537951f85701edf07a71c0b38e279a5 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9537951f85701edf07a71c0b38e279a5 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9537951f85701edf07a71c0b38e279a5))
  :named haseqTm_refine_9537951f85701edf07a71c0b38e279a5))

; Encoding query formula : forall (t: Type)
;   (i: Prims.nat)
;   (l: Prims.list t)
;   (j: Prims.nat)
;   (t: Type)
;   (i: Prims.nat)
;   (l: Prims.list t)
;   (j: Prims.nat{i << i \/ i === i /\ (l << l \/ l === l /\ j << j)})
;   (_: Prims.squash (i <= FStar.List.Tot.Base.length l /\ j < i)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list t & Prims.list t).
;     FStar.List.Tot.Base.splitAt i l == b ==>
;     (forall (b: Prims.list t) (b: Prims.list t).
;         b == (b, b) ==>
;         (forall (pure_result: Prims.unit).
;             (let l_1, l_2 = FStar.List.Tot.Base.splitAt i l in
;               (match FStar.List.Tot.Base.length l < i with
;                 | true ->
;                   FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                   FStar.List.Tot.Base.length l_2 == 0
;                 | _ ->
;                   FStar.List.Tot.Base.length l_1 == i /\
;                   FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - i)
;               <:
;               Prims.prop) ==>
;             j < FStar.List.Tot.Base.length b ==>
;             (i << i \/ i === i /\ (l << l \/ l === l /\ j << j) ==> j < FStar.List.Tot.Base.length b
;             ) /\
;             (forall (any_result: j: Prims.nat{i << i \/ i === i /\ (l << l \/ l === l /\ j << j)}).
;                 j == any_result ==>
;                 (forall (any_result: t).
;                     FStar.List.Tot.Base.index b j == any_result ==>
;                     i << i \/ i === i /\ (l << l \/ l === l /\ j << j) ==>
;                     j < FStar.List.Tot.Base.length l))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_reindex_left’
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
   ;; def=FStar.List.Pure.Properties.fst(132,0-141,58); use=FStar.List.Pure.Properties.fst(132,0-141,58)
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
       (HasType @x0 (Tm_type uu___884))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.list uu___884 @x0))
       (HasType @x3 Prims.nat)
       (HasType @x4 (Tm_type uu___884))
       (HasType @x5 Prims.nat)
       (HasType @x6 (Prims.list uu___884 @x4))
       (HasType
        @x7
        (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 uu___884 @x5 @x1 @x4 @x0 @x6 @x2 @x3))
       (HasType @x8 (Tm_refine_9537951f85701edf07a71c0b38e279a5 uu___884 @x5 @x4 @x6 @x7)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(135,13-138,53)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType
           @x9
           (FStar.Pervasives.Native.tuple2
            uu___884
            uu___884
            (Prims.list uu___884 @x4)
            (Prims.list uu___884 @x4)))
          ;; def=FStar.List.Pure.Properties.fst(136,12-136,37); use=FStar.List.Pure.Properties.fst(136,12-136,37)
          (= (FStar.List.Tot.Base.splitAt uu___884 @x4 @x5 @x6) @x9))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(135,13-138,53)
         (forall ((@x10 Term))
          (! (implies
            (HasType @x10 (Prims.list uu___884 @x4))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(135,13-138,53)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 (Prims.list uu___884 @x4))
                ;; def=FStar.List.Pure.Properties.fst(136,12-136,23); use=FStar.List.Pure.Properties.fst(136,12-136,23)
                (=
                 @x9
                 (FStar.Pervasives.Native.Mktuple2
                  uu___884
                  uu___884
                  (Prims.list uu___884 @x4)
                  (Prims.list uu___884 @x4)
                  @x10
                  @x11)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(137,8-137,22)
               (forall ((@x12 Term))
                (! (implies
                  (and
                   (HasType @x12 Prims.unit)
                   (let ((@lb13 (FStar.List.Tot.Base.splitAt uu___884 @x4 @x5 @x6)))
                    (let
                      ((@lb14 (Prims.op_LessThan (FStar.List.Tot.Base.length uu___884 @x4 @x6) @x5)))
                     (ite
                      (= @lb14 (BoxBool true))
                      ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(137,8-137,22)
                      (and
                       ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(137,8-137,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___884
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
                        (FStar.List.Tot.Base.length uu___884 @x4 @x6))
                       ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(137,8-137,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___884
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))
                        (BoxInt 0)))
                      ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(137,8-137,22)
                      (and
                       ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(137,8-137,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___884
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
                        @x5)
                       ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(137,8-137,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___884
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))
                        (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___884 @x4 @x6) @x5))))))
                   ;; def=FStar.List.Pure.Properties.fst(138,8-138,23); use=FStar.List.Pure.Properties.fst(138,8-138,23)
                   (<
                    (BoxInt_proj_0 @x7)
                    (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___884 @x4 @x10))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(138,8-138,52)
                  (and
                   (implies
                    ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                    ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                    (or
                     ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                     (Valid
                      ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                      (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x1))
                     ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                     (and
                      ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                      (Valid
                       ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                       (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x5 @x1))
                      ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                      (or
                       ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                       (Valid
                        ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                        (Prims.precedes
                         uu___884
                         uu___884
                         (Prims.list uu___884 @x4)
                         (Prims.list uu___884 @x0)
                         @x6
                         @x2))
                       ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                         (Prims.op_Equals_Equals_Equals
                          uu___884
                          (Prims.list uu___884 @x4)
                          (Prims.list uu___884 @x0)
                          @x6
                          @x2))
                        ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x7 @x3))))))
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                    (or
                     label_1
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(138,38-138,39)
                     (<
                      (BoxInt_proj_0 @x7)
                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___884 @x4 @x10)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(138,8-138,52)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType
                        @x13
                        (Tm_refine_58be3c3bab24d5054ceb9d54a3827217
                         uu___884
                         @x5
                         @x1
                         @x4
                         @x0
                         @x6
                         @x2
                         @x3))
                       ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=FStar.List.Pure.Properties.fst(138,8-138,52)
                       (= @x7 @x13))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(138,8-138,52)
                      (forall ((@x14 Term))
                       (! (implies
                         (and
                          (HasType @x14 @x4)
                          ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(138,8-138,52)
                          (= (FStar.List.Tot.Base.index uu___884 @x4 @x10 @x7) @x14)
                          ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                          ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                          (or
                           ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                           (Valid
                            ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x1))
                           ;; def=FStar.List.Pure.Properties.fst(132,46-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                           (and
                            ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                            (Valid
                             ;; def=FStar.List.Pure.Properties.fst(132,46-132,47); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                             (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x5 @x1))
                            ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                            (or
                             ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                             (Valid
                              ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                              (Prims.precedes
                               uu___884
                               uu___884
                               (Prims.list uu___884 @x4)
                               (Prims.list uu___884 @x0)
                               @x6
                               @x2))
                             ;; def=FStar.List.Pure.Properties.fst(132,54-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                             (and
                              ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                              (Valid
                               ;; def=FStar.List.Pure.Properties.fst(132,54-132,55); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                               (Prims.op_Equals_Equals_Equals
                                uu___884
                                (Prims.list uu___884 @x4)
                                (Prims.list uu___884 @x0)
                                @x6
                                @x2))
                              ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                              (Valid
                               ;; def=FStar.List.Pure.Properties.fst(139,2-141,58); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                               (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x7 @x3)))))))
                         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                         (or
                          label_2
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(138,51-138,52)
                          (<
                           (BoxInt_proj_0 @x7)
                           (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___884 @x4 @x6)))))
                        :qid @query.6)))
                     :qid @query.5))))
                 :qid @query.4)))
              :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_reindex_left, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___851 () Universe)
; t : Type (Type)
(declare-fun x_a3c25452b55eea76673f3915f98ad479_1 () Term)
; binder_x_a3c25452b55eea76673f3915f98ad479_1
;;; Fact-ids: 
(assert
 (! (HasType x_a3c25452b55eea76673f3915f98ad479_1 (Tm_type uu___851))
  :named binder_x_a3c25452b55eea76673f3915f98ad479_1))
; i : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list t (Prims.list t)
(declare-fun x_b4a705461a157c8f4987ce638999ec61_3 () Term)
; binder_x_b4a705461a157c8f4987ce638999ec61_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_b4a705461a157c8f4987ce638999ec61_3
   (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1))
  :named binder_x_b4a705461a157c8f4987ce638999ec61_3))
; j : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_4 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_4 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.List.Pure.Properties.lemma_splitAt_reindex_right
 (Universe Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_splitAt_reindex_right@tok (Universe) Term)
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
(declare-fun Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(148,14-148,47); use=FStar.List.Pure.Properties.fst(153,2-155,53)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad355c266f9d05ebbcc891fbe615afd9))
  :named refinement_kinding_Tm_refine_ad355c266f9d05ebbcc891fbe615afd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(148,14-148,47); use=FStar.List.Pure.Properties.fst(153,2-155,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.List.Pure.Properties.fst(148,14-148,27); use=FStar.List.Pure.Properties.fst(153,2-155,53)
      (<=
       (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_a3c25452b55eea76673f3915f98ad479_1
         x_b4a705461a157c8f4987ce638999ec61_3)))
      ;; def=FStar.List.Pure.Properties.fst(148,31-148,47); use=FStar.List.Pure.Properties.fst(153,2-155,53)
      (<
       (BoxInt_proj_0
        (Prims.op_Addition x_bb4e1c9af0265270f8e7a5f250f730e2_4 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_a3c25452b55eea76673f3915f98ad479_1
         x_b4a705461a157c8f4987ce638999ec61_3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 @u2)))
    :qid refinement_interpretation_Tm_refine_ad355c266f9d05ebbcc891fbe615afd9))
  :named refinement_interpretation_Tm_refine_ad355c266f9d05ebbcc891fbe615afd9))
; haseq for Tm_refine_ad355c266f9d05ebbcc891fbe615afd9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(148,14-148,47); use=FStar.List.Pure.Properties.fst(153,2-155,53)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 @u0))))
    :qid haseqTm_refine_ad355c266f9d05ebbcc891fbe615afd9))
  :named haseqTm_refine_ad355c266f9d05ebbcc891fbe615afd9))
; Encoding query formula : (forall (_:
;     Prims.squash (i <= FStar.List.Tot.Base.length l /\ j + i < FStar.List.Tot.Base.length l)).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list t & Prims.list t).
;       FStar.List.Tot.Base.splitAt i l == b ==>
;       (forall (b: Prims.list t) (b: Prims.list t).
;           b == (b, b) ==>
;           (forall (pure_result: Prims.unit).
;               (let l_1, l_2 = FStar.List.Tot.Base.splitAt i l in
;                 (match FStar.List.Tot.Base.length l < i with
;                   | true ->
;                     FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                     FStar.List.Tot.Base.length l_2 == 0
;                   | _ ->
;                     FStar.List.Tot.Base.length l_1 == i /\
;                     FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - i)
;                 <:
;                 Prims.prop) ==>
;               j < FStar.List.Tot.Base.length b ==>
;               j < FStar.List.Tot.Base.length b /\
;               (forall (any_result: Prims.nat).
;                   j == any_result ==>
;                   (forall (any_result: t).
;                       FStar.List.Tot.Base.index b j == any_result ==>
;                       j + i >= 0 /\ j + i < FStar.List.Tot.Base.length l))))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     i <= FStar.List.Tot.Base.length l /\ j + i < FStar.List.Tot.Base.length l /\
;     (forall (pure_result: Prims.unit).
;         (let _, right = FStar.List.Tot.Base.splitAt i l in
;           j < FStar.List.Tot.Base.length right /\
;           FStar.List.Tot.Base.index right j == FStar.List.Tot.Base.index l (j + i)) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (i == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(i = 0) ==>
;           (forall (b: Prims.int).
;               i == b ==>
;               i - 1 >= 0 /\
;               (forall (return_val: Prims.nat).
;                   return_val == i - 1 ==>
;                   Cons? l /\
;                   (forall (any_result: Prims.list t).
;                       l == any_result ==>
;                       (forall (any_result: Prims.list t).
;                           FStar.List.Tot.Base.tl l == any_result ==>
;                           (i - 1 << i \/
;                             i - 1 === i /\
;                             (FStar.List.Tot.Base.tl l << l \/
;                               FStar.List.Tot.Base.tl l === l /\ j << j)) /\
;                           (forall (any_result: Prims.nat).
;                               j == any_result ==>
;                               i - 1 <= FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                               j + (i - 1) < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                               (forall (pure_result: Prims.unit).
;                                   (let _, right =
;                                       FStar.List.Tot.Base.splitAt (i - 1) (FStar.List.Tot.Base.tl l)
;                                     in
;                                     j < FStar.List.Tot.Base.length right /\
;                                     FStar.List.Tot.Base.index right j ==
;                                     FStar.List.Tot.Base.index (FStar.List.Tot.Base.tl l)
;                                       (j + (i - 1))) ==>
;                                   k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_reindex_right’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Tm_refine_ad355c266f9d05ebbcc891fbe615afd9 uu___851))
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(153,2-155,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple2
             uu___851
             uu___851
             (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
             (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)))
           ;; def=FStar.List.Pure.Properties.fst(150,12-150,37); use=FStar.List.Pure.Properties.fst(153,2-155,53)
           (=
            (FStar.List.Tot.Base.splitAt
             uu___851
             x_a3c25452b55eea76673f3915f98ad479_1
             x_bb4e1c9af0265270f8e7a5f250f730e2_2
             x_b4a705461a157c8f4987ce638999ec61_3)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(153,2-155,53)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(153,2-155,53)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1))
                 ;; def=FStar.List.Pure.Properties.fst(150,12-150,23); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                 (=
                  @x1
                  (FStar.Pervasives.Native.Mktuple2
                   uu___851
                   uu___851
                   (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
                   (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
                   @x2
                   @x3)))
                ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    (let
                      ((@lb5
                        (FStar.List.Tot.Base.splitAt
                         uu___851
                         x_a3c25452b55eea76673f3915f98ad479_1
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                         x_b4a705461a157c8f4987ce638999ec61_3)))
                     (let
                       ((@lb6
                         (Prims.op_LessThan
                          (FStar.List.Tot.Base.length
                           uu___851
                           x_a3c25452b55eea76673f3915f98ad479_1
                           x_b4a705461a157c8f4987ce638999ec61_3)
                          x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
                      (ite
                       (= @lb6 (BoxBool true))
                       ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___851
                          x_a3c25452b55eea76673f3915f98ad479_1
                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                         (FStar.List.Tot.Base.length
                          uu___851
                          x_a3c25452b55eea76673f3915f98ad479_1
                          x_b4a705461a157c8f4987ce638999ec61_3))
                        ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___851
                          x_a3c25452b55eea76673f3915f98ad479_1
                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                         (BoxInt 0)))
                       ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___851
                          x_a3c25452b55eea76673f3915f98ad479_1
                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2)
                        ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                        (=
                         (FStar.List.Tot.Base.length
                          uu___851
                          x_a3c25452b55eea76673f3915f98ad479_1
                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                         (Prims.op_Subtraction
                          (FStar.List.Tot.Base.length
                           uu___851
                           x_a3c25452b55eea76673f3915f98ad479_1
                           x_b4a705461a157c8f4987ce638999ec61_3)
                          x_bb4e1c9af0265270f8e7a5f250f730e2_2))))))
                    ;; def=FStar.List.Pure.Properties.fst(152,8-152,24); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                    (<
                     (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length uu___851 x_a3c25452b55eea76673f3915f98ad479_1 @x3))))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(146,66-146,67)
                    (or
                     label_1
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                     (<
                      (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                      (BoxInt_proj_0
                       (FStar.List.Tot.Base.length uu___851 x_a3c25452b55eea76673f3915f98ad479_1 @x3))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.nat)
                        ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                        (= x_bb4e1c9af0265270f8e7a5f250f730e2_4 @x5))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 x_a3c25452b55eea76673f3915f98ad479_1)
                           ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                           (=
                            (FStar.List.Tot.Base.index
                             uu___851
                             x_a3c25452b55eea76673f3915f98ad479_1
                             @x3
                             x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                            @x6))
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                           (or
                            label_2
                            ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                            (>=
                             (BoxInt_proj_0
                              (Prims.op_Addition
                               x_bb4e1c9af0265270f8e7a5f250f730e2_4
                               x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                             (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                           (or
                            label_3
                            ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                            (<
                             (BoxInt_proj_0
                              (Prims.op_Addition
                               x_bb4e1c9af0265270f8e7a5f250f730e2_4
                               x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                             (BoxInt_proj_0
                              (FStar.List.Tot.Base.length
                               uu___851
                               x_a3c25452b55eea76673f3915f98ad479_1
                               x_b4a705461a157c8f4987ce638999ec61_3))))))
                         :qid @query.6)))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.List.Pure.Properties.fst(148,14-148,27); use=FStar.List.Pure.Properties.fst(153,2-155,53)
        (<=
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___851
           x_a3c25452b55eea76673f3915f98ad479_1
           x_b4a705461a157c8f4987ce638999ec61_3)))
        ;; def=FStar.List.Pure.Properties.fst(148,31-148,47); use=FStar.List.Pure.Properties.fst(153,2-155,53)
        (<
         (BoxInt_proj_0
          (Prims.op_Addition
           x_bb4e1c9af0265270f8e7a5f250f730e2_4
           x_bb4e1c9af0265270f8e7a5f250f730e2_2))
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___851
           x_a3c25452b55eea76673f3915f98ad479_1
           x_b4a705461a157c8f4987ce638999ec61_3)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(153,2-155,53)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_4 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.splitAt
                 uu___851
                 x_a3c25452b55eea76673f3915f98ad479_1
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_b4a705461a157c8f4987ce638999ec61_3)))
             ;; def=FStar.List.Pure.Properties.fst(152,8-152,60); use=FStar.List.Pure.Properties.fst(153,2-155,53)
             (and
              ;; def=FStar.List.Pure.Properties.fst(152,8-152,24); use=FStar.List.Pure.Properties.fst(153,2-155,53)
              (or
               label_5
               ;; def=FStar.List.Pure.Properties.fst(152,8-152,24); use=FStar.List.Pure.Properties.fst(153,2-155,53)
               (<
                (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___851
                  x_a3c25452b55eea76673f3915f98ad479_1
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))))
              ;; def=FStar.List.Pure.Properties.fst(152,28-152,60); use=FStar.List.Pure.Properties.fst(153,2-155,53)
              (or
               label_6
               ;; def=FStar.List.Pure.Properties.fst(152,28-152,60); use=FStar.List.Pure.Properties.fst(153,2-155,53)
               (=
                (FStar.List.Tot.Base.index
                 uu___851
                 x_a3c25452b55eea76673f3915f98ad479_1
                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)
                 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                (FStar.List.Tot.Base.index
                 uu___851
                 x_a3c25452b55eea76673f3915f98ad479_1
                 x_b4a705461a157c8f4987ce638999ec61_3
                 (Prims.op_Addition
                  x_bb4e1c9af0265270f8e7a5f250f730e2_4
                  x_bb4e1c9af0265270f8e7a5f250f730e2_2)))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(153,2-155,53)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(153,2-155,53)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(153,2-155,53)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(153,2-155,53)
             (ApplyTT @x0 @x1)))
          :qid @query.8)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(153,2-155,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(153,2-155,53)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(153,2-155,53)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(153,2-155,53)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(153,2-155,53)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(153,2-155,53)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.10)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(153,2-155,53)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(146,47-154,5); use=FStar.List.Pure.Properties.fst(153,8-154,5)
            (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                (ApplyTT @x1 @x2)))
              :qid @query.11)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(153,2-155,53)
            (not
             ;; def=FStar.List.Pure.Properties.fst(146,47-154,5); use=FStar.List.Pure.Properties.fst(153,8-154,5)
             (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(153,2-155,53)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.int)
                ;; def=FStar.List.Pure.Properties.fst(146,47-155,5); use=FStar.List.Pure.Properties.fst(153,8-155,5)
                (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 @x2))
               ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(153,2-155,53)
               (and
                ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(155,37-155,44)
                (or
                 label_7
                 ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(155,37-155,44)
                 (>=
                  (BoxInt_proj_0
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                  (BoxInt_proj_0 (BoxInt 0))))
                ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.nat)
                    ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                    (= @x3 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(155,49-155,50)
                    (or
                     label_8
                     ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(155,49-155,50)
                     (BoxBool_proj_0
                      (Prims.uu___is_Cons
                       uu___851
                       x_a3c25452b55eea76673f3915f98ad479_1
                       x_b4a705461a157c8f4987ce638999ec61_3)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1))
                        ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                        (= x_b4a705461a157c8f4987ce638999ec61_3 @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1))
                           ;; def=FStar.List.Pure.Properties.fst(146,55-155,51); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                           (=
                            (FStar.List.Tot.Base.tl
                             uu___851
                             x_a3c25452b55eea76673f3915f98ad479_1
                             x_b4a705461a157c8f4987ce638999ec61_3)
                            @x5))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                          (and
                           ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                           (or
                            label_9
                            ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                            (Valid
                             ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                             (Prims.precedes
                              U_zero
                              U_zero
                              Prims.nat
                              Prims.nat
                              (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                              x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                            ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                            (and
                             ;; def=FStar.List.Pure.Properties.fst(146,47-146,48); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                             (Valid
                              ;; def=FStar.List.Pure.Properties.fst(146,47-146,48); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                              (Prims.op_Equals_Equals_Equals
                               U_zero
                               Prims.nat
                               Prims.nat
                               (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                               x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                             ;; def=FStar.List.Pure.Properties.fst(146,55-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                             (or
                              ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                              (Valid
                               ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                               (Prims.precedes
                                uu___851
                                uu___851
                                (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
                                (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
                                (FStar.List.Tot.Base.tl
                                 uu___851
                                 x_a3c25452b55eea76673f3915f98ad479_1
                                 x_b4a705461a157c8f4987ce638999ec61_3)
                                x_b4a705461a157c8f4987ce638999ec61_3))
                              ;; def=FStar.List.Pure.Properties.fst(146,55-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                              (and
                               ;; def=FStar.List.Pure.Properties.fst(146,55-146,56); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                               (Valid
                                ;; def=FStar.List.Pure.Properties.fst(146,55-146,56); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                                (Prims.op_Equals_Equals_Equals
                                 uu___851
                                 (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
                                 (Prims.list uu___851 x_a3c25452b55eea76673f3915f98ad479_1)
                                 (FStar.List.Tot.Base.tl
                                  uu___851
                                  x_a3c25452b55eea76673f3915f98ad479_1
                                  x_b4a705461a157c8f4987ce638999ec61_3)
                                 x_b4a705461a157c8f4987ce638999ec61_3))
                               ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                               (Valid
                                ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(155,52-155,53)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 Prims.nat
                                 Prims.nat
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_4))))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.nat)
                               ;; def=FStar.List.Pure.Properties.fst(146,66-146,67); use=FStar.List.Pure.Properties.fst(153,2-155,53)
                               (= x_bb4e1c9af0265270f8e7a5f250f730e2_4 @x6))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                              (and
                               ;; def=FStar.List.Pure.Properties.fst(148,14-148,27); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                               (or
                                label_10
                                ;; def=FStar.List.Pure.Properties.fst(148,14-148,27); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                (<=
                                 (BoxInt_proj_0
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                   (BoxInt 1)))
                                 (BoxInt_proj_0
                                  (FStar.List.Tot.Base.length
                                   uu___851
                                   x_a3c25452b55eea76673f3915f98ad479_1
                                   (FStar.List.Tot.Base.tl
                                    uu___851
                                    x_a3c25452b55eea76673f3915f98ad479_1
                                    x_b4a705461a157c8f4987ce638999ec61_3)))))
                               ;; def=FStar.List.Pure.Properties.fst(148,31-148,47); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                               (or
                                label_11
                                ;; def=FStar.List.Pure.Properties.fst(148,31-148,47); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                (<
                                 (BoxInt_proj_0
                                  (Prims.op_Addition
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                    (BoxInt 1))))
                                 (BoxInt_proj_0
                                  (FStar.List.Tot.Base.length
                                   uu___851
                                   x_a3c25452b55eea76673f3915f98ad479_1
                                   (FStar.List.Tot.Base.tl
                                    uu___851
                                    x_a3c25452b55eea76673f3915f98ad479_1
                                    x_b4a705461a157c8f4987ce638999ec61_3)))))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType @x7 Prims.unit)
                                   (let
                                     ((@lb8
                                       (FStar.List.Tot.Base.splitAt
                                        uu___851
                                        x_a3c25452b55eea76673f3915f98ad479_1
                                        (Prims.op_Subtraction
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                         (BoxInt 1))
                                        (FStar.List.Tot.Base.tl
                                         uu___851
                                         x_a3c25452b55eea76673f3915f98ad479_1
                                         x_b4a705461a157c8f4987ce638999ec61_3))))
                                    ;; def=FStar.List.Pure.Properties.fst(152,8-152,60); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                    (and
                                     ;; def=FStar.List.Pure.Properties.fst(152,8-152,24); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                     (<
                                      (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                                      (BoxInt_proj_0
                                       (FStar.List.Tot.Base.length
                                        uu___851
                                        x_a3c25452b55eea76673f3915f98ad479_1
                                        (FStar.Pervasives.Native.Mktuple2_@_2 @lb8))))
                                     ;; def=FStar.List.Pure.Properties.fst(152,28-152,60); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                     (=
                                      (FStar.List.Tot.Base.index
                                       uu___851
                                       x_a3c25452b55eea76673f3915f98ad479_1
                                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)
                                       x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                                      (FStar.List.Tot.Base.index
                                       uu___851
                                       x_a3c25452b55eea76673f3915f98ad479_1
                                       (FStar.List.Tot.Base.tl
                                        uu___851
                                        x_a3c25452b55eea76673f3915f98ad479_1
                                        x_b4a705461a157c8f4987ce638999ec61_3)
                                       (Prims.op_Addition
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                        (Prims.op_Subtraction
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                         (BoxInt 1))))))))
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(155,9-155,36)
                                   (ApplyTT @x1 @x7)))
                                 :qid @query.17))))
                             :qid @query.16))))
                         :qid @query.15)))
                      :qid @query.14))))
                  :qid @query.13))))
              :qid @query.12)))))
         :qid @query.9)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_reindex_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___851 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun
 Tm_refine_58be3c3bab24d5054ceb9d54a3827217
 (Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(146,47-155,53)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
  :named refinement_kinding_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(146,47-155,53)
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
      (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(146,47-155,53)
      ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(146,47-155,53)
      (or
       ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x4))
       ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(146,47-155,53)
       (and
        ;; def=FStar.List.Pure.Properties.fst(146,47-146,48); use=FStar.List.Pure.Properties.fst(146,47-146,48)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(146,47-146,48); use=FStar.List.Pure.Properties.fst(146,47-146,48)
         (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x3 @x4))
        ;; def=FStar.List.Pure.Properties.fst(146,55-155,53); use=FStar.List.Pure.Properties.fst(146,55-155,53)
        (or
         ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
         (Valid
          ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
          (Prims.precedes @u2 @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x6) @x7 @x8))
         ;; def=FStar.List.Pure.Properties.fst(146,55-155,53); use=FStar.List.Pure.Properties.fst(146,55-155,53)
         (and
          ;; def=FStar.List.Pure.Properties.fst(146,55-146,56); use=FStar.List.Pure.Properties.fst(146,55-146,56)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(146,55-146,56); use=FStar.List.Pure.Properties.fst(146,55-146,56)
           (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x6) @x7 @x8))
          ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(153,2-155,53)
           (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x9))))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
  :named refinement_interpretation_Tm_refine_58be3c3bab24d5054ceb9d54a3827217))
; haseq for Tm_refine_58be3c3bab24d5054ceb9d54a3827217
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(146,47-155,53)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_58be3c3bab24d5054ceb9d54a3827217))
  :named haseqTm_refine_58be3c3bab24d5054ceb9d54a3827217))
(declare-fun Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(148,14-148,47); use=FStar.List.Pure.Properties.fst(147,2-147,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e6a90bd8728fe253b979d9a6b04417a7))
  :named refinement_kinding_Tm_refine_e6a90bd8728fe253b979d9a6b04417a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(148,14-148,47); use=FStar.List.Pure.Properties.fst(147,2-147,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.List.Pure.Properties.fst(148,14-148,27); use=FStar.List.Pure.Properties.fst(147,2-147,7)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x4 @x5)))
      ;; def=FStar.List.Pure.Properties.fst(148,31-148,47); use=FStar.List.Pure.Properties.fst(147,2-147,7)
      (<
       (BoxInt_proj_0 (Prims.op_Addition @x6 @x3))
       (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x4 @x5)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e6a90bd8728fe253b979d9a6b04417a7))
  :named refinement_interpretation_Tm_refine_e6a90bd8728fe253b979d9a6b04417a7))
; haseq for Tm_refine_e6a90bd8728fe253b979d9a6b04417a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(148,14-148,47); use=FStar.List.Pure.Properties.fst(147,2-147,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e6a90bd8728fe253b979d9a6b04417a7))
  :named haseqTm_refine_e6a90bd8728fe253b979d9a6b04417a7))

; Encoding query formula : forall (t: Type)
;   (i: Prims.nat)
;   (l: Prims.list t)
;   (j: Prims.nat)
;   (t: Type)
;   (i: Prims.nat)
;   (l: Prims.list t)
;   (j: Prims.nat{i << i \/ i === i /\ (l << l \/ l === l /\ j << j)})
;   (_: Prims.squash (i <= FStar.List.Tot.Base.length l /\ j + i < FStar.List.Tot.Base.length l)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list t & Prims.list t).
;     FStar.List.Tot.Base.splitAt i l == b ==>
;     (forall (b: Prims.list t) (b: Prims.list t).
;         b == (b, b) ==>
;         (forall (pure_result: Prims.unit).
;             (let l_1, l_2 = FStar.List.Tot.Base.splitAt i l in
;               (match FStar.List.Tot.Base.length l < i with
;                 | true ->
;                   FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                   FStar.List.Tot.Base.length l_2 == 0
;                 | _ ->
;                   FStar.List.Tot.Base.length l_1 == i /\
;                   FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - i)
;               <:
;               Prims.prop) ==>
;             j < FStar.List.Tot.Base.length b ==>
;             (i << i \/ i === i /\ (l << l \/ l === l /\ j << j) ==> j < FStar.List.Tot.Base.length b
;             ) /\
;             (forall (any_result: j: Prims.nat{i << i \/ i === i /\ (l << l \/ l === l /\ j << j)}).
;                 j == any_result ==>
;                 (forall (any_result: t).
;                     FStar.List.Tot.Base.index b j == any_result ==>
;                     j + i >= 0 /\ j + i < FStar.List.Tot.Base.length l))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_reindex_right’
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
   ;; def=FStar.List.Pure.Properties.fst(146,0-155,53); use=FStar.List.Pure.Properties.fst(146,0-155,53)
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
       (HasType @x0 (Tm_type uu___851))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.list uu___851 @x0))
       (HasType @x3 Prims.nat)
       (HasType @x4 (Tm_type uu___851))
       (HasType @x5 Prims.nat)
       (HasType @x6 (Prims.list uu___851 @x4))
       (HasType
        @x7
        (Tm_refine_58be3c3bab24d5054ceb9d54a3827217 uu___851 @x5 @x1 @x4 @x0 @x6 @x2 @x3))
       (HasType @x8 (Tm_refine_e6a90bd8728fe253b979d9a6b04417a7 uu___851 @x5 @x4 @x6 @x7)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(149,13-152,61)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType
           @x9
           (FStar.Pervasives.Native.tuple2
            uu___851
            uu___851
            (Prims.list uu___851 @x4)
            (Prims.list uu___851 @x4)))
          ;; def=FStar.List.Pure.Properties.fst(150,12-150,37); use=FStar.List.Pure.Properties.fst(150,12-150,37)
          (= (FStar.List.Tot.Base.splitAt uu___851 @x4 @x5 @x6) @x9))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(149,13-152,61)
         (forall ((@x10 Term))
          (! (implies
            (HasType @x10 (Prims.list uu___851 @x4))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(149,13-152,61)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 (Prims.list uu___851 @x4))
                ;; def=FStar.List.Pure.Properties.fst(150,12-150,23); use=FStar.List.Pure.Properties.fst(150,12-150,23)
                (=
                 @x9
                 (FStar.Pervasives.Native.Mktuple2
                  uu___851
                  uu___851
                  (Prims.list uu___851 @x4)
                  (Prims.list uu___851 @x4)
                  @x10
                  @x11)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(151,8-151,22)
               (forall ((@x12 Term))
                (! (implies
                  (and
                   (HasType @x12 Prims.unit)
                   (let ((@lb13 (FStar.List.Tot.Base.splitAt uu___851 @x4 @x5 @x6)))
                    (let
                      ((@lb14 (Prims.op_LessThan (FStar.List.Tot.Base.length uu___851 @x4 @x6) @x5)))
                     (ite
                      (= @lb14 (BoxBool true))
                      ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(151,8-151,22)
                      (and
                       ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(151,8-151,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___851
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
                        (FStar.List.Tot.Base.length uu___851 @x4 @x6))
                       ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(151,8-151,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___851
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))
                        (BoxInt 0)))
                      ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(151,8-151,22)
                      (and
                       ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(151,8-151,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___851
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
                        @x5)
                       ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(151,8-151,22)
                       (=
                        (FStar.List.Tot.Base.length
                         uu___851
                         @x4
                         (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))
                        (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___851 @x4 @x6) @x5))))))
                   ;; def=FStar.List.Pure.Properties.fst(152,8-152,24); use=FStar.List.Pure.Properties.fst(152,8-152,24)
                   (<
                    (BoxInt_proj_0 @x7)
                    (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___851 @x4 @x11))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(152,8-152,60)
                  (and
                   (implies
                    ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                    ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                    (or
                     ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                     (Valid
                      ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                      (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x1))
                     ;; def=FStar.List.Pure.Properties.fst(146,47-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                     (and
                      ;; def=FStar.List.Pure.Properties.fst(146,47-146,48); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                      (Valid
                       ;; def=FStar.List.Pure.Properties.fst(146,47-146,48); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                       (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x5 @x1))
                      ;; def=FStar.List.Pure.Properties.fst(146,55-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                      (or
                       ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                       (Valid
                        ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                        (Prims.precedes
                         uu___851
                         uu___851
                         (Prims.list uu___851 @x4)
                         (Prims.list uu___851 @x0)
                         @x6
                         @x2))
                       ;; def=FStar.List.Pure.Properties.fst(146,55-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                       (and
                        ;; def=FStar.List.Pure.Properties.fst(146,55-146,56); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(146,55-146,56); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                         (Prims.op_Equals_Equals_Equals
                          uu___851
                          (Prims.list uu___851 @x4)
                          (Prims.list uu___851 @x0)
                          @x6
                          @x2))
                        ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(153,2-155,53); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x7 @x3))))))
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                    (or
                     label_1
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(152,40-152,41)
                     (<
                      (BoxInt_proj_0 @x7)
                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___851 @x4 @x11)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(152,8-152,60)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType
                        @x13
                        (Tm_refine_58be3c3bab24d5054ceb9d54a3827217
                         uu___851
                         @x5
                         @x1
                         @x4
                         @x0
                         @x6
                         @x2
                         @x3))
                       ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=FStar.List.Pure.Properties.fst(152,8-152,60)
                       (= @x7 @x13))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(152,8-152,60)
                      (forall ((@x14 Term))
                       (! (implies
                         (and
                          (HasType @x14 @x4)
                          ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(152,8-152,60)
                          (= (FStar.List.Tot.Base.index uu___851 @x4 @x11 @x7) @x14))
                         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                          (or
                           label_2
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                           (>=
                            (BoxInt_proj_0 (Prims.op_Addition @x7 @x5))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                          (or
                           label_3
                           ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(152,53-152,60)
                           (<
                            (BoxInt_proj_0 (Prims.op_Addition @x7 @x5))
                            (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___851 @x4 @x6))))))
                        :qid @query.6)))
                     :qid @query.5))))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_splitAt_reindex_right, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.split3 (Universe Term Term Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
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
; Equation for FStar.List.Tot.Base.split3
;;; Fact-ids: Name FStar.List.Tot.Base.split3; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(492,4-492,10); use=FStar.List.Tot.Base.fst(492,4-492,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.split3 @u0 @x1 @x2 @x3)
     (let ((@lb4 (FStar.List.Tot.Base.splitAt @u0 @x1 @x3 @x2)))
      (let ((@lb5 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
       (ite
        (is-Prims.Cons @lb5)
        (FStar.Pervasives.Native.Mktuple3
         @u0
         @u0
         @u0
         (Prims.list @u0 @x1)
         @x1
         (Prims.list @u0 @x1)
         (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
         (Prims.Cons_@hd @lb5)
         (Prims.Cons_@tl @lb5))
        Tm_unit))))
    :pattern ((FStar.List.Tot.Base.split3 @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.split3))
  :named equation_FStar.List.Tot.Base.split3))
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
;;; Fact-ids: Name FStar.List.Tot.Base.split3; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(492,4-492,10); use=FStar.List.Tot.Base.fst(492,4-492,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2)))
     (HasType
      (FStar.List.Tot.Base.split3 @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple3 @u0 @u0 @u0 (Prims.list @u0 @x1) @x1 (Prims.list @u0 @x1))))
    :pattern ((FStar.List.Tot.Base.split3 @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.split3))
  :named typing_FStar.List.Tot.Base.split3))
(push) ;; push{1
; universe local constant
(declare-fun uu___164 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type) (l: Prims.list t) (n: Prims.nat{n < FStar.List.Tot.Base.length l}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (let a, b, c = FStar.List.Tot.Base.split3 l n in
;           l == a @ b :: c) ==>
;         p pure_result) ==>
;     n <= FStar.List.Tot.Base.length l /\
;     (forall (pure_result: Prims.unit).
;         (let l1, l2 = FStar.List.Tot.Base.splitAt n l in
;           l1 @ l2 == l /\ FStar.List.Tot.Base.length l1 = n) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_split3_append’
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
       (HasType @x0 (Tm_type uu___164))
       (HasType @x1 (Prims.list uu___164 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___164 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(169,2-169,26)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (let ((@lb5 (FStar.List.Tot.Base.split3 uu___164 @x0 @x1 @x2)))
               ;; def=FStar.List.Pure.Properties.fst(168,8-168,30); use=FStar.List.Pure.Properties.fst(169,2-169,26)
               (or
                label_2
                ;; def=FStar.List.Pure.Properties.fst(168,8-168,30); use=FStar.List.Pure.Properties.fst(169,2-169,26)
                (=
                 @x1
                 (FStar.List.Tot.Base.append
                  uu___164
                  @x0
                  (FStar.Pervasives.Native.Mktuple3_@_1 @lb5)
                  (Prims.Cons
                   uu___164
                   @x0
                   (FStar.Pervasives.Native.Mktuple3_@_2 @lb5)
                   (FStar.Pervasives.Native.Mktuple3_@_3 @lb5)))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(169,2-169,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(169,2-169,26)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(169,2-169,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(169,2-169,26)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(169,2-169,26)
         (and
          ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(169,2-169,22)
          (or
           label_3
           ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(169,2-169,22)
           (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___164 @x0 @x1))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(169,2-169,26)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              (let ((@lb5 (FStar.List.Tot.Base.splitAt uu___164 @x0 @x2 @x1)))
               ;; def=FStar.List.Pure.Properties.fst(78,14-78,48); use=FStar.List.Pure.Properties.fst(169,2-169,22)
               (and
                ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(169,2-169,22)
                (=
                 (FStar.List.Tot.Base.append
                  uu___164
                  @x0
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                 @x1)
                ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(169,2-169,22)
                (=
                 (FStar.List.Tot.Base.length
                  uu___164
                  @x0
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(169,2-169,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(169,2-169,26)
              (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___158 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type) (l: Prims.list t) (n: Prims.nat{n < FStar.List.Tot.Base.length l}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (let _, b, _ = FStar.List.Tot.Base.split3 l n in
;           b == FStar.List.Tot.Base.index l n) ==>
;         p pure_result) ==>
;     n < FStar.List.Tot.Base.length l /\
;     (forall (pure_result: Prims.unit).
;         (let _, l2 = FStar.List.Tot.Base.splitAt n l in
;           FStar.List.Tot.Base.length l2 > 0 /\
;           FStar.List.Tot.Base.hd l2 == FStar.List.Tot.Base.index l n) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_split3_index’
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
       (HasType @x0 (Tm_type uu___158))
       (HasType @x1 (Prims.list uu___158 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___158 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(179,2-179,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (let ((@lb5 (FStar.List.Tot.Base.split3 uu___158 @x0 @x1 @x2)))
               ;; def=FStar.List.Pure.Properties.fst(178,8-178,22); use=FStar.List.Pure.Properties.fst(179,2-179,28)
               (or
                label_2
                ;; def=FStar.List.Pure.Properties.fst(178,8-178,22); use=FStar.List.Pure.Properties.fst(179,2-179,28)
                (=
                 (FStar.Pervasives.Native.Mktuple3_@_2 @lb5)
                 (FStar.List.Tot.Base.index uu___158 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(179,2-179,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(179,2-179,28)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(179,2-179,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(179,2-179,28)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(179,2-179,28)
         (and
          ;; def=FStar.List.Pure.Properties.fst(108,14-108,28); use=FStar.List.Pure.Properties.fst(179,2-179,24)
          (or
           label_3
           ;; def=FStar.List.Pure.Properties.fst(108,14-108,28); use=FStar.List.Pure.Properties.fst(179,2-179,24)
           (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___158 @x0 @x1))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(179,2-179,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              (let ((@lb5 (FStar.List.Tot.Base.splitAt uu___158 @x0 @x2 @x1)))
               ;; def=FStar.List.Pure.Properties.fst(111,14-111,49); use=FStar.List.Pure.Properties.fst(179,2-179,24)
               (and
                ;; def=FStar.List.Pure.Properties.fst(111,14-111,27); use=FStar.List.Pure.Properties.fst(179,2-179,24)
                (>
                 (BoxInt_proj_0
                  (FStar.List.Tot.Base.length
                   uu___158
                   @x0
                   (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
                 (BoxInt_proj_0 (BoxInt 0)))
                ;; def=FStar.List.Pure.Properties.fst(111,31-111,49); use=FStar.List.Pure.Properties.fst(179,2-179,24)
                (=
                 (FStar.List.Tot.Base.hd uu___158 @x0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                 (FStar.List.Tot.Base.index uu___158 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(179,2-179,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(179,2-179,28)
              (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___192 () Universe)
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
 (! ;; def=FStar.List.Pure.Properties.fst(185,14-185,18); use=FStar.List.Pure.Properties.fst(189,2-189,20)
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
; Encoding query formula : forall (t: Type) (l: Prims.list t) (n: Prims.nat{n < FStar.List.Tot.Base.length l}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (b: Prims.list t & t & Prims.list t).
;         FStar.List.Tot.Base.split3 l n == b ==>
;         (forall (b: Prims.list t) (b: t) (b: Prims.list t). b == (b, b, b) ==> Prims.hasEq Prims.nat
;         )) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (let a, _, c = FStar.List.Tot.Base.split3 l n in
;             FStar.List.Tot.Base.length a = n /\
;             FStar.List.Tot.Base.length c = FStar.List.Tot.Base.length l - n - 1) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (let l_1, l_2 = FStar.List.Tot.Base.splitAt n l in
;             (match FStar.List.Tot.Base.length l < n with
;               | true ->
;                 FStar.List.Tot.Base.length l_1 == FStar.List.Tot.Base.length l /\
;                 FStar.List.Tot.Base.length l_2 == 0
;               | _ ->
;                 FStar.List.Tot.Base.length l_1 == n /\
;                 FStar.List.Tot.Base.length l_2 = FStar.List.Tot.Base.length l - n)
;             <:
;             Prims.prop) ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_split3_length’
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
       (HasType @x0 (Tm_type uu___192))
       (HasType @x1 (Prims.list uu___192 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___192 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.List.Pure.Properties.fst(189,2-189,20); use=FStar.List.Pure.Properties.fst(189,2-189,20)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(189,2-189,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType
               @x4
               (FStar.Pervasives.Native.tuple3
                uu___192
                uu___192
                uu___192
                (Prims.list uu___192 @x0)
                @x0
                (Prims.list uu___192 @x0)))
              ;; def=FStar.List.Pure.Properties.fst(187,12-187,32); use=FStar.List.Pure.Properties.fst(189,2-189,20)
              (= (FStar.List.Tot.Base.split3 uu___192 @x0 @x1 @x2) @x4))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(189,2-189,20)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Prims.list uu___192 @x0))
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 @x0)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (Prims.list uu___192 @x0))
                       ;; def=FStar.List.Pure.Properties.fst(187,12-187,19); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                       (=
                        @x4
                        (FStar.Pervasives.Native.Mktuple3
                         uu___192
                         uu___192
                         uu___192
                         (Prims.list uu___192 @x0)
                         @x0
                         (Prims.list uu___192 @x0)
                         @x5
                         @x6
                         @x7)))
                      ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(188,19-188,20)
                      (or
                       label_1
                       ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                       (Valid
                        ;; def=Prims.fst(90,23-90,30); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                        (Prims.hasEq U_zero Prims.nat))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(189,2-189,20)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               (let ((@lb5 (FStar.List.Tot.Base.split3 uu___192 @x0 @x1 @x2)))
                ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                (and
                 ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                 (or
                  label_3
                  ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                  (=
                   (FStar.List.Tot.Base.length
                    uu___192
                    @x0
                    (FStar.Pervasives.Native.Mktuple3_@_1 @lb5))
                   @x2))
                 ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                 (or
                  label_4
                  ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                  (=
                   (FStar.List.Tot.Base.length
                    uu___192
                    @x0
                    (FStar.Pervasives.Native.Mktuple3_@_3 @lb5))
                   (Prims.op_Subtraction
                    (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___192 @x0 @x1) @x2)
                    (BoxInt 1)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(189,2-189,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(189,2-189,20)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(189,2-189,20)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(189,2-189,20)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(189,2-189,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              (let ((@lb5 (FStar.List.Tot.Base.splitAt uu___192 @x0 @x2 @x1)))
               (let ((@lb6 (Prims.op_LessThan (FStar.List.Tot.Base.length uu___192 @x0 @x1) @x2)))
                (ite
                 (= @lb6 (BoxBool true))
                 ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(189,2-189,16)
                 (and
                  ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(189,2-189,16)
                  (=
                   (FStar.List.Tot.Base.length
                    uu___192
                    @x0
                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                   (FStar.List.Tot.Base.length uu___192 @x0 @x1))
                  ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(189,2-189,16)
                  (=
                   (FStar.List.Tot.Base.length
                    uu___192
                    @x0
                    (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                   (BoxInt 0)))
                 ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(189,2-189,16)
                 (and
                  ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(189,2-189,16)
                  (=
                   (FStar.List.Tot.Base.length
                    uu___192
                    @x0
                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                   @x2)
                  ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(189,2-189,16)
                  (=
                   (FStar.List.Tot.Base.length
                    uu___192
                    @x0
                    (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
                   (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___192 @x0 @x1) @x2)))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(189,2-189,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(189,2-189,20)
              (ApplyTT @x3 @x4)))
            :qid @query.8)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1009 () Universe)
(declare-fun label_29 () Bool)
(declare-fun label_28 () Bool)
(declare-fun label_27 () Bool)
(declare-fun label_26 () Bool)
(declare-fun label_25 () Bool)
(declare-fun label_24 () Bool)
(declare-fun label_23 () Bool)
(declare-fun label_22 () Bool)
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
(declare-fun Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(195,29-195,68); use=FStar.List.Pure.Properties.fst(195,29-195,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96))
  :named refinement_kinding_Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(195,29-195,68); use=FStar.List.Pure.Properties.fst(195,29-195,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(195,36-195,49)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))
      ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(195,53-195,66)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96))
  :named refinement_interpretation_Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96))
; haseq for Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(195,29-195,68); use=FStar.List.Pure.Properties.fst(195,29-195,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e1caa79ad07a91cb0bb18b57b71c5e96))
  :named haseqTm_refine_e1caa79ad07a91cb0bb18b57b71c5e96))
(declare-fun Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(200,38-224,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8ff07fd74a5090ee29a69c6834a79d53))
  :named refinement_kinding_Tm_refine_8ff07fd74a5090ee29a69c6834a79d53))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(200,38-224,4)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(200,38-224,4)
      (=
       (FStar.Pervasives.Native.fst
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 @x3)
        (FStar.List.Tot.Base.splitAt @u2 @x3 (Prims.op_Addition @x4 (BoxInt 1)) @x5))
       (FStar.Pervasives.Native.fst
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 @x3)
        (FStar.List.Tot.Base.splitAt @u2 @x3 (Prims.op_Addition @x4 (BoxInt 1)) @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_8ff07fd74a5090ee29a69c6834a79d53))
  :named refinement_interpretation_Tm_refine_8ff07fd74a5090ee29a69c6834a79d53))
; haseq for Tm_refine_8ff07fd74a5090ee29a69c6834a79d53
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(200,38-224,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_8ff07fd74a5090ee29a69c6834a79d53))
  :named haseqTm_refine_8ff07fd74a5090ee29a69c6834a79d53))







; Encoding query formula : forall (t: Type)
;   (l1: Prims.list t)
;   (l2: Prims.list t)
;   (n: Prims.nat{n < FStar.List.Tot.Base.length l1 /\ n < FStar.List.Tot.Base.length l2}).
;   n + 1 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n + 1 ==>
;       (forall (any_result: Prims.list t & Prims.list t).
;           FStar.List.Tot.Base.splitAt (n + 1) l1 == any_result ==>
;           (forall (any_result: Prims.list t).
;               FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n + 1) l1) == any_result ==>
;               n + 1 >= 0 /\
;               (forall (return_val: Prims.nat).
;                   return_val == n + 1 ==>
;                   (forall (any_result: Prims.list t & Prims.list t).
;                       FStar.List.Tot.Base.splitAt (n + 1) l2 == any_result ==>
;                       (forall (any_result: Prims.list t).
;                           FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n + 1) l2) ==
;                           any_result ==>
;                           (forall (any_result: Prims.prop).
;                               FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n + 1) l1) ==
;                               FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n + 1) l2) ==
;                               any_result ==>
;                               n + 1 >= 0 /\
;                               (forall (return_val: Prims.nat).
;                                   return_val == n + 1 ==>
;                                   (forall (any_result: Prims.list t & Prims.list t).
;                                       FStar.List.Tot.Base.splitAt (n + 1) l1 == any_result ==>
;                                       (forall (any_result: Prims.list t).
;                                           FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n +
;                                                   1)
;                                                 l1) ==
;                                           any_result ==>
;                                           n + 1 >= 0))) /\
;                               (forall (_:
;                                   Prims.squash (FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                             (n + 1)
;                                             l1) ==
;                                       FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n +
;                                               1)
;                                             l2))).
;                                   (* - Could not prove post-condition *)
;                                   (n < FStar.List.Tot.Base.length l1 /\
;                                     n < FStar.List.Tot.Base.length l2 ==>
;                                     n < FStar.List.Tot.Base.length l1) /\
;                                   (forall (any_result:
;                                       n:
;                                       Prims.nat
;                                         { n < FStar.List.Tot.Base.length l1 /\
;                                           n < FStar.List.Tot.Base.length l2 }).
;                                       n == any_result ==>
;                                       (forall (any_result: Prims.list t & t & Prims.list t).
;                                           FStar.List.Tot.Base.split3 l1 n == any_result ==>
;                                           (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;                                               any_result == (b, b, b) ==>
;                                               n < FStar.List.Tot.Base.length l1 /\
;                                               n < FStar.List.Tot.Base.length l2 ==>
;                                               n < FStar.List.Tot.Base.length l2))))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n + 1) l1) ==
;       FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt (n + 1) l2) /\
;       (forall (pure_result: Prims.unit).
;           (let a1, b1, _ = FStar.List.Tot.Base.split3 l1 n in
;             (let a2, b2, _ = FStar.List.Tot.Base.split3 l2 n in
;               a1 == a2 /\ b1 == b2)
;             <:
;             Prims.prop) ==>
;           p pure_result) ==>
;       (n < FStar.List.Tot.Base.length l1 /\ n < FStar.List.Tot.Base.length l2 ==>
;         n < FStar.List.Tot.Base.length l1) /\
;       (forall (any_result:
;           n: Prims.nat{n < FStar.List.Tot.Base.length l1 /\ n < FStar.List.Tot.Base.length l2}).
;           n == any_result ==>
;           (forall (any_result: Prims.list t & t & Prims.list t).
;               FStar.List.Tot.Base.split3 l1 n == any_result ==>
;               (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;                   any_result == (b, b, b) ==>
;                   (n < FStar.List.Tot.Base.length l1 /\ n < FStar.List.Tot.Base.length l2 ==>
;                     n < FStar.List.Tot.Base.length l2) /\
;                   (forall (any_result:
;                       n:
;                       Prims.nat
;                         {n < FStar.List.Tot.Base.length l1 /\ n < FStar.List.Tot.Base.length l2}).
;                       n == any_result ==>
;                       (forall (any_result: Prims.list t & t & Prims.list t).
;                           FStar.List.Tot.Base.split3 l2 n == any_result ==>
;                           (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;                               any_result == (b, b, b) ==>
;                               (n < FStar.List.Tot.Base.length l1 /\
;                                 n < FStar.List.Tot.Base.length l2 ==>
;                                 n < FStar.List.Tot.Base.length l1) /\
;                               (forall (any_result:
;                                   n:
;                                   Prims.nat
;                                     { n < FStar.List.Tot.Base.length l1 /\
;                                       n < FStar.List.Tot.Base.length l2 }).
;                                   n == any_result ==>
;                                   (forall (pure_result: Prims.unit).
;                                       (let a, b, c = FStar.List.Tot.Base.split3 l1 n in
;                                         l1 == a @ b :: c) ==>
;                                       (n < FStar.List.Tot.Base.length l1 /\
;                                         n < FStar.List.Tot.Base.length l2 ==>
;                                         n < FStar.List.Tot.Base.length l2) /\
;                                       (forall (any_result:
;                                           n:
;                                           Prims.nat
;                                             { n < FStar.List.Tot.Base.length l1 /\
;                                               n < FStar.List.Tot.Base.length l2 }).
;                                           n == any_result ==>
;                                           (forall (pure_result: Prims.unit).
;                                               (let a, b, c = FStar.List.Tot.Base.split3 l2 n in
;                                                 l2 == a @ b :: c) ==>
;                                               (n < FStar.List.Tot.Base.length l1 /\
;                                                 n < FStar.List.Tot.Base.length l2 ==>
;                                                 n < FStar.List.Tot.Base.length l1) /\
;                                               (forall (any_result:
;                                                   n:
;                                                   Prims.nat
;                                                     { n < FStar.List.Tot.Base.length l1 /\
;                                                       n < FStar.List.Tot.Base.length l2 }).
;                                                   n == any_result ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       (let a, _, c =
;                                                           FStar.List.Tot.Base.split3 l1 n
;                                                         in
;                                                         FStar.List.Tot.Base.length a = n /\
;                                                         FStar.List.Tot.Base.length c =
;                                                         FStar.List.Tot.Base.length l1 - n - 1) ==>
;                                                       (n < FStar.List.Tot.Base.length l1 /\
;                                                         n < FStar.List.Tot.Base.length l2 ==>
;                                                         n < FStar.List.Tot.Base.length l2) /\
;                                                       (forall (any_result:
;                                                           n:
;                                                           Prims.nat
;                                                             { n < FStar.List.Tot.Base.length l1 /\
;                                                               n < FStar.List.Tot.Base.length l2 }).
;                                                           n == any_result ==>
;                                                           (forall (pure_result: Prims.unit).
;                                                               (let a, _, c =
;                                                                   FStar.List.Tot.Base.split3 l2 n
;                                                                 in
;                                                                 FStar.List.Tot.Base.length a = n /\
;                                                                 FStar.List.Tot.Base.length c =
;                                                                 FStar.List.Tot.Base.length l2 - n -
;                                                                 1) ==>
;                                                               (forall (pure_result: Prims.unit).
;                                                                   b @ b :: b == (b @ [b]) @ b ==>
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       b @ b :: b == (b @ [b]) @ b ==>
;                                                                       n + 1 >= 0 /\
;                                                                       (forall (return_val:
;                                                                           Prims.nat).
;                                                                           return_val == n + 1 ==>
;                                                                           (forall (any_result:
;                                                                               Prims.list t &
;                                                                               Prims.list t).
;                                                                               FStar.List.Tot.Base.splitAt
;                                                                                 (n + 1)
;                                                                                 l1 ==
;                                                                               any_result ==>
;                                                                               (forall (b:
;                                                                                   Prims.list t)
;                                                                                   (b: Prims.list t).
;                                                                                   any_result ==
;                                                                                   (b,
;                                                                                   b) ==>
;                                                                                   n + 1 >= 0 /\
;                                                                                   (forall (return_val:
;                                                                                       Prims.nat).
;                                                                                       return_val ==
;                                                                                       n + 1 ==>
;                                                                                       (forall (any_result:
;                                                                                           Prims.list
;                                                                                             t &
;                                                                                           Prims.list
;                                                                                             t).
;                                                                                           FStar.List.Tot.Base.splitAt
;                                                                                             (n + 1)
;                                                                                             l2 ==
;                                                                                           any_result ==>
;                                                                                           (forall (b:
;                                                                                               Prims.list
;                                                                                                 t)
;                                                                                               (b:
;                                                                                               Prims.list
;                                                                                                 t).
;                                                                                               any_result ==
;                                                                                               (b,
;                                                                                               b) ==>
;                                                                                               n + 1 >=
;                                                                                               0 /\
;                                                                                               (forall
;                                                                                                   (return_val:
;                                                                                                   Prims.nat)
;                                                                                                 .
;                                                                                                   return_val ==
;                                                                                                   n +
;                                                                                                   1 ==>
;                                                                                                   n +
;                                                                                                   1 <=
;                                                                                                   FStar.List.Tot.Base.length
;                                                                                                     l1
;                                                                                                    /\
;                                                                                                   (forall
;                                                                                                       (pure_result:
;                                                                                                       Prims.unit)
;                                                                                                     .
;                                                                                                       (
;                                                                                                         let
;                                                                                                         l1,
;                                                                                                         l2
;                                                                                                         =
;                                                                                                           FStar.List.Tot.Base.splitAt
;                                                                                                             (
;                                                                                                               n +
;                                                                                                               1
;                                                                                                             )
;                                                                                                             l1
; 
;                                                                                                         in
;                                                                                                         l1 @
;                                                                                                         l2 ==
;                                                                                                         l1 /\
;                                                                                                         FStar.List.Tot.Base.length
;                                                                                                           l1
;                                                                                                          =
;                                                                                                         n +
;                                                                                                         1
;                                                                                                       ) ==>
;                                                                                                       n +
;                                                                                                       1 >=
;                                                                                                       0 /\
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (return_val:
;                                                                                                           Prims.nat)
;                                                                                                         .
;                                                                                                           return_val ==
;                                                                                                           n +
;                                                                                                           1 ==>
;                                                                                                           n +
;                                                                                                           1 <=
;                                                                                                           FStar.List.Tot.Base.length
;                                                                                                             l2
;                                                                                                            /\
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (pure_result:
;                                                                                                               Prims.unit)
;                                                                                                             .
;                                                                                                               (
;                                                                                                                 let
;                                                                                                                 l1,
;                                                                                                                 l2
;                                                                                                                 =
;                                                                                                                   FStar.List.Tot.Base.splitAt
;                                                                                                                     (
;                                                                                                                       n +
;                                                                                                                       1
;                                                                                                                     )
;                                                                                                                     l2
; 
;                                                                                                                 in
;                                                                                                                 l1 @
;                                                                                                                 l2 ==
;                                                                                                                 l2 /\
;                                                                                                                 FStar.List.Tot.Base.length
;                                                                                                                   l1
;                                                                                                                  =
;                                                                                                                 n +
;                                                                                                                 1
;                                                                                                               ) ==>
;                                                                                                               n +
;                                                                                                               1 >=
;                                                                                                               0 /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (return_val:
;                                                                                                                   Prims.nat)
;                                                                                                                 .
;                                                                                                                   return_val ==
;                                                                                                                   n +
;                                                                                                                   1 ==>
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (pure_result:
;                                                                                                                       Prims.unit)
;                                                                                                                     .
;                                                                                                                       (
;                                                                                                                         let
;                                                                                                                         l_1,
;                                                                                                                         l_2
;                                                                                                                         =
;                                                                                                                           FStar.List.Tot.Base.splitAt
;                                                                                                                             (
;                                                                                                                               n +
;                                                                                                                               1
;                                                                                                                             )
;                                                                                                                             l1
; 
;                                                                                                                         in
;                                                                                                                         (
;                                                                                                                           match
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l1
;                                                                                                                              <
;                                                                                                                             n +
;                                                                                                                             1
;                                                                                                                           with
;                                                                                                                           | true ->
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l_1
;                                                                                                                              ==
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l1
;                                                                                                                              /\
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l_2
;                                                                                                                              ==
;                                                                                                                             0
;                                                                                                                           | _ ->
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l_1
;                                                                                                                              ==
;                                                                                                                             n +
;                                                                                                                             1 /\
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l_2
;                                                                                                                              =
;                                                                                                                             FStar.List.Tot.Base.length
;                                                                                                                               l1
;                                                                                                                              -
;                                                                                                                             (n +
;                                                                                                                             1)
;                                                                                                                         )
;                                                                                                                         <:
;                                                                                                                         Prims.prop
;                                                                                                                       ) ==>
;                                                                                                                       n +
;                                                                                                                       1 >=
;                                                                                                                       0 /\
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (return_val:
;                                                                                                                           Prims.nat)
;                                                                                                                         .
;                                                                                                                           return_val ==
;                                                                                                                           n +
;                                                                                                                           1 ==>
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (pure_result:
;                                                                                                                               Prims.unit)
;                                                                                                                             .
;                                                                                                                               (
;                                                                                                                                 let
;                                                                                                                                 l_1,
;                                                                                                                                 l_2
;                                                                                                                                 =
;                                                                                                                                   FStar.List.Tot.Base.splitAt
;                                                                                                                                     (
;                                                                                                                                       n +
;                                                                                                                                       1
;                                                                                                                                     )
;                                                                                                                                     l2
; 
;                                                                                                                                 in
;                                                                                                                                 (
;                                                                                                                                   match
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l2
;                                                                                                                                      <
;                                                                                                                                     n +
;                                                                                                                                     1
;                                                                                                                                   with
;                                                                                                                                   | true ->
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l_1
;                                                                                                                                      ==
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l2
;                                                                                                                                      /\
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l_2
;                                                                                                                                      ==
;                                                                                                                                     0
;                                                                                                                                   | _ ->
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l_1
;                                                                                                                                      ==
;                                                                                                                                     n +
;                                                                                                                                     1 /\
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l_2
;                                                                                                                                      =
;                                                                                                                                     FStar.List.Tot.Base.length
;                                                                                                                                       l2
;                                                                                                                                      -
;                                                                                                                                     (n +
;                                                                                                                                     1)
;                                                                                                                                 )
;                                                                                                                                 <:
;                                                                                                                                 Prims.prop
;                                                                                                                               ) ==>
;                                                                                                                               b @
;                                                                                                                               b ==
;                                                                                                                               (b @
;                                                                                                                               [
;                                                                                                                                 b
;                                                                                                                               ]) @
;                                                                                                                               b /\
;                                                                                                                               FStar.List.Tot.Base.length
;                                                                                                                                 b
;                                                                                                                                ==
;                                                                                                                               FStar.List.Tot.Base.length
;                                                                                                                                 (
;                                                                                                                                   b @
;                                                                                                                                   [
;                                                                                                                                     b
;                                                                                                                                   ]
;                                                                                                                                 )
;                                                                                                                                /\
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (pure_result:
;                                                                                                                                   Prims.unit)
;                                                                                                                                 .
;                                                                                                                                   b ==
;                                                                                                                                   b @
;                                                                                                                                   [
;                                                                                                                                     b
;                                                                                                                                   ] /\
;                                                                                                                                   b ==
;                                                                                                                                   b ==>
;                                                                                                                                   b @
;                                                                                                                                   b ==
;                                                                                                                                   (b @
;                                                                                                                                   [
;                                                                                                                                     b
;                                                                                                                                   ]) @
;                                                                                                                                   b /\
;                                                                                                                                   FStar.List.Tot.Base.length
;                                                                                                                                     b
;                                                                                                                                    ==
;                                                                                                                                   FStar.List.Tot.Base.length
;                                                                                                                                     (
;                                                                                                                                       b @
;                                                                                                                                       [
;                                                                                                                                         b
;                                                                                                                                       ]
;                                                                                                                                     )
;                                                                                                                                    /\
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (pure_result:
;                                                                                                                                       Prims.unit)
;                                                                                                                                     .
;                                                                                                                                       b ==
;                                                                                                                                       b @
;                                                                                                                                       [
;                                                                                                                                         b
;                                                                                                                                       ] /\
;                                                                                                                                       b ==
;                                                                                                                                       b ==>
;                                                                                                                                       b @
;                                                                                                                                       [
;                                                                                                                                         b
;                                                                                                                                       ] ==
;                                                                                                                                       b @
;                                                                                                                                       [
;                                                                                                                                         b
;                                                                                                                                       ] /\
;                                                                                                                                       FStar.List.Tot.Base.length
;                                                                                                                                         [
;                                                                                                                                           b
;                                                                                                                                         ]
;                                                                                                                                        ==
;                                                                                                                                       FStar.List.Tot.Base.length
;                                                                                                                                         [
;                                                                                                                                           b
;                                                                                                                                         ]
;                                                                                                                                        /\
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (pure_result:
;                                                                                                                                           Prims.unit)
;                                                                                                                                         .
;                                                                                                                                           b ==
;                                                                                                                                           b /\
;                                                                                                                                           [
;                                                                                                                                             b
;                                                                                                                                           ] ==
;                                                                                                                                           [
;                                                                                                                                             b
;                                                                                                                                           ] ==>
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (any_result:
;                                                                                                                                               Prims.unit)
;                                                                                                                                             .
;                                                                                                                                               p
;                                                                                                                                                 any_result
; 
;                                                                                                                                           )
;                                                                                                                                       )
;                                                                                                                                   )
;                                                                                                                               )
;                                                                                                                           )
;                                                                                                                       )
;                                                                                                                   )
;                                                                                                               )
;                                                                                                           )
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))))))))))
;                                                   )))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_split3_on_same_leftprefix’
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
       (HasType @x0 (Tm_type uu___1009))
       (HasType @x1 (Prims.list uu___1009 @x0))
       (HasType @x2 (Prims.list uu___1009 @x0))
       (HasType @x3 (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 uu___1009 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(197,28-197,33)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(200,38-224,4)
        (>= (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
           (= @x4 (Prims.op_Addition @x3 (BoxInt 1))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType
               @x5
               (FStar.Pervasives.Native.tuple2
                uu___1009
                uu___1009
                (Prims.list uu___1009 @x0)
                (Prims.list uu___1009 @x0)))
              ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.List.Pure.Properties.fst(200,38-224,4)
              (=
               (FStar.List.Tot.Base.splitAt uu___1009 @x0 (Prims.op_Addition @x3 (BoxInt 1)) @x1)
               @x5))
             ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.list uu___1009 @x0))
                 ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                 (=
                  (FStar.Pervasives.Native.fst
                   uu___1009
                   uu___1009
                   (Prims.list uu___1009 @x0)
                   (Prims.list uu___1009 @x0)
                   (FStar.List.Tot.Base.splitAt uu___1009 @x0 (Prims.op_Addition @x3 (BoxInt 1)) @x1))
                  @x6))
                ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(197,54-197,59)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                  (>= (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.nat)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                     (= @x7 (Prims.op_Addition @x3 (BoxInt 1))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType
                         @x8
                         (FStar.Pervasives.Native.tuple2
                          uu___1009
                          uu___1009
                          (Prims.list uu___1009 @x0)
                          (Prims.list uu___1009 @x0)))
                        ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                        (=
                         (FStar.List.Tot.Base.splitAt
                          uu___1009
                          @x0
                          (Prims.op_Addition @x3 (BoxInt 1))
                          @x2)
                         @x8))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 (Prims.list uu___1009 @x0))
                           ;; def=Prims.fst(160,48-160,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                           (=
                            (FStar.Pervasives.Native.fst
                             uu___1009
                             uu___1009
                             (Prims.list uu___1009 @x0)
                             (Prims.list uu___1009 @x0)
                             (FStar.List.Tot.Base.splitAt
                              uu___1009
                              @x0
                              (Prims.op_Addition @x3 (BoxInt 1))
                              @x2))
                            @x9))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 Prims.prop)
                              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                              (=
                               (Prims.eq2
                                uu___1009
                                (Prims.list uu___1009 @x0)
                                (FStar.Pervasives.Native.fst
                                 uu___1009
                                 uu___1009
                                 (Prims.list uu___1009 @x0)
                                 (Prims.list uu___1009 @x0)
                                 (FStar.List.Tot.Base.splitAt
                                  uu___1009
                                  @x0
                                  (Prims.op_Addition @x3 (BoxInt 1))
                                  @x1))
                                (FStar.Pervasives.Native.fst
                                 uu___1009
                                 uu___1009
                                 (Prims.list uu___1009 @x0)
                                 (Prims.list uu___1009 @x0)
                                 (FStar.List.Tot.Base.splitAt
                                  uu___1009
                                  @x0
                                  (Prims.op_Addition @x3 (BoxInt 1))
                                  @x2)))
                               @x10))
                             ;; def=FStar.List.Pure.Properties.fst(200,38-224,4); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                             (and
                              ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(196,2-196,7)
                              (or
                               label_3
                               ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                               (>=
                                (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1)))
                                (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 Prims.nat)
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                  (= @x11 (Prims.op_Addition @x3 (BoxInt 1))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x12
                                      (FStar.Pervasives.Native.tuple2
                                       uu___1009
                                       uu___1009
                                       (Prims.list uu___1009 @x0)
                                       (Prims.list uu___1009 @x0)))
                                     ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                     (=
                                      (FStar.List.Tot.Base.splitAt
                                       uu___1009
                                       @x0
                                       (Prims.op_Addition @x3 (BoxInt 1))
                                       @x1)
                                      @x12))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (and
                                        (HasType @x13 (Prims.list uu___1009 @x0))
                                        ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                        (=
                                         (FStar.Pervasives.Native.fst
                                          uu___1009
                                          uu___1009
                                          (Prims.list uu___1009 @x0)
                                          (Prims.list uu___1009 @x0)
                                          (FStar.List.Tot.Base.splitAt
                                           uu___1009
                                           @x0
                                           (Prims.op_Addition @x3 (BoxInt 1))
                                           @x1))
                                         @x13))
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(196,2-196,7)
                                       (or
                                        label_4
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                        (>=
                                         (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1)))
                                         (BoxInt_proj_0 (BoxInt 0)))))
                                      :qid @query.10)))
                                   :qid @query.9)))
                                :qid @query.8))
                              ;; def=FStar.List.Pure.Properties.fst(200,38-224,4); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                              (forall ((@x11 Term))
                               (! (implies
                                 (HasType
                                  @x11
                                  (Tm_refine_8ff07fd74a5090ee29a69c6834a79d53
                                   uu___1009
                                   @x0
                                   @x3
                                   @x1
                                   @x2))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                 (and
                                  (implies
                                   ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                   (and
                                    ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                    (<
                                     (BoxInt_proj_0 @x3)
                                     (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))
                                    ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                    (<
                                     (BoxInt_proj_0 @x3)
                                     (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x2))))
                                   ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(198,41-198,42)
                                   (or
                                    label_5
                                    ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                    (<
                                     (BoxInt_proj_0 @x3)
                                     (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x12
                                       (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96
                                        uu___1009
                                        @x0
                                        @x1
                                        @x2))
                                      ;; def=FStar.List.Tot.Base.fst(491,35-491,36); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                      (= @x3 @x12))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x13
                                          (FStar.Pervasives.Native.tuple3
                                           uu___1009
                                           uu___1009
                                           uu___1009
                                           (Prims.list uu___1009 @x0)
                                           @x0
                                           (Prims.list uu___1009 @x0)))
                                         ;; def=FStar.List.Pure.Properties.fst(198,18-198,42); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                         (= (FStar.List.Tot.Base.split3 uu___1009 @x0 @x1 @x3) @x13))
                                        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (HasType @x14 (Prims.list uu___1009 @x0))
                                           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (HasType @x15 @x0)
                                              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 (Prims.list uu___1009 @x0))
                                                  ;; def=FStar.List.Pure.Properties.fst(198,18-198,28); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                  (=
                                                   @x13
                                                   (FStar.Pervasives.Native.Mktuple3
                                                    uu___1009
                                                    uu___1009
                                                    uu___1009
                                                    (Prims.list uu___1009 @x0)
                                                    @x0
                                                    (Prims.list uu___1009 @x0)
                                                    @x14
                                                    @x15
                                                    @x16))
                                                  ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                  (<
                                                   (BoxInt_proj_0 @x3)
                                                   (BoxInt_proj_0
                                                    (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))
                                                  ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                  (<
                                                   (BoxInt_proj_0 @x3)
                                                   (BoxInt_proj_0
                                                    (FStar.List.Tot.Base.length uu___1009 @x0 @x2))))
                                                 ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(199,41-199,42)
                                                 (or
                                                  label_6
                                                  ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                  (<
                                                   (BoxInt_proj_0 @x3)
                                                   (BoxInt_proj_0
                                                    (FStar.List.Tot.Base.length uu___1009 @x0 @x2)))))
                                                :qid @query.16)))
                                             :qid @query.15)))
                                          :qid @query.14)))
                                       :qid @query.13)))
                                    :qid @query.12))))
                                :qid @query.11))))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(200,38-224,4)
           (=
            (FStar.Pervasives.Native.fst
             uu___1009
             uu___1009
             (Prims.list uu___1009 @x0)
             (Prims.list uu___1009 @x0)
             (FStar.List.Tot.Base.splitAt uu___1009 @x0 (Prims.op_Addition @x3 (BoxInt 1)) @x1))
            (FStar.Pervasives.Native.fst
             uu___1009
             uu___1009
             (Prims.list uu___1009 @x0)
             (Prims.list uu___1009 @x0)
             (FStar.List.Tot.Base.splitAt uu___1009 @x0 (Prims.op_Addition @x3 (BoxInt 1)) @x2)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(200,38-224,4)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_7 (HasType @x5 Prims.unit))
               (let ((@lb6 (FStar.List.Tot.Base.split3 uu___1009 @x0 @x1 @x3)))
                (let ((@lb7 (FStar.List.Tot.Base.split3 uu___1009 @x0 @x2 @x3)))
                 ;; def=FStar.List.Pure.Properties.fst(200,14-200,34); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                 (and
                  ;; def=FStar.List.Pure.Properties.fst(200,14-200,22); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                  (or
                   label_8
                   ;; def=FStar.List.Pure.Properties.fst(200,14-200,22); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                   (=
                    (FStar.Pervasives.Native.Mktuple3_@_1 @lb6)
                    (FStar.Pervasives.Native.Mktuple3_@_1 @lb7)))
                  ;; def=FStar.List.Pure.Properties.fst(200,26-200,34); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                  (or
                   label_9
                   ;; def=FStar.List.Pure.Properties.fst(200,26-200,34); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                   (=
                    (FStar.Pervasives.Native.Mktuple3_@_2 @lb6)
                    (FStar.Pervasives.Native.Mktuple3_@_2 @lb7)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(200,38-224,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(200,38-224,4)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(200,38-224,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                (ApplyTT @x4 @x5)))
             :qid @query.18)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(201,29-201,30)
            (and
             ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(201,29-201,30)
             (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))
             ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(201,29-201,30)
             (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x2))))
            ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(201,29-201,30)
            (or
             label_10
             ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(201,29-201,30)
             (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 uu___1009 @x0 @x1 @x2))
               ;; def=FStar.List.Tot.Base.fst(491,35-491,36); use=FStar.List.Pure.Properties.fst(200,38-224,4)
               (= @x3 @x5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Pervasives.Native.tuple3
                    uu___1009
                    uu___1009
                    uu___1009
                    (Prims.list uu___1009 @x0)
                    @x0
                    (Prims.list uu___1009 @x0)))
                  ;; def=FStar.List.Pure.Properties.fst(201,6-201,30); use=FStar.List.Pure.Properties.fst(201,6-201,30)
                  (= (FStar.List.Tot.Base.split3 uu___1009 @x0 @x1 @x3) @x6))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Prims.list uu___1009 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 (Prims.list uu___1009 @x0))
                           ;; def=FStar.List.Pure.Properties.fst(201,6-201,16); use=FStar.List.Pure.Properties.fst(201,6-201,16)
                           (=
                            @x6
                            (FStar.Pervasives.Native.Mktuple3
                             uu___1009
                             uu___1009
                             uu___1009
                             (Prims.list uu___1009 @x0)
                             @x0
                             (Prims.list uu___1009 @x0)
                             @x7
                             @x8
                             @x9)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                          (and
                           (implies
                            ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(202,29-202,30)
                            (and
                             ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(202,29-202,30)
                             (<
                              (BoxInt_proj_0 @x3)
                              (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))
                             ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(202,29-202,30)
                             (<
                              (BoxInt_proj_0 @x3)
                              (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x2))))
                            ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(202,29-202,30)
                            (or
                             label_11
                             ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(202,29-202,30)
                             (<
                              (BoxInt_proj_0 @x3)
                              (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1009 @x0 @x2)))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType
                                @x10
                                (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96 uu___1009 @x0 @x1 @x2))
                               ;; def=FStar.List.Tot.Base.fst(491,35-491,36); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                               (= @x3 @x10))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x11
                                   (FStar.Pervasives.Native.tuple3
                                    uu___1009
                                    uu___1009
                                    uu___1009
                                    (Prims.list uu___1009 @x0)
                                    @x0
                                    (Prims.list uu___1009 @x0)))
                                  ;; def=FStar.List.Pure.Properties.fst(202,6-202,30); use=FStar.List.Pure.Properties.fst(202,6-202,30)
                                  (= (FStar.List.Tot.Base.split3 uu___1009 @x0 @x2 @x3) @x11))
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (HasType @x12 (Prims.list uu___1009 @x0))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (HasType @x13 @x0)
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (and
                                           (HasType @x14 (Prims.list uu___1009 @x0))
                                           ;; def=FStar.List.Pure.Properties.fst(202,6-202,16); use=FStar.List.Pure.Properties.fst(202,6-202,16)
                                           (=
                                            @x11
                                            (FStar.Pervasives.Native.Mktuple3
                                             uu___1009
                                             uu___1009
                                             uu___1009
                                             (Prims.list uu___1009 @x0)
                                             @x0
                                             (Prims.list uu___1009 @x0)
                                             @x12
                                             @x13
                                             @x14)))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                          (and
                                           (implies
                                            ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(203,25-203,26)
                                            (and
                                             ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(203,25-203,26)
                                             (<
                                              (BoxInt_proj_0 @x3)
                                              (BoxInt_proj_0
                                               (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))
                                             ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(203,25-203,26)
                                             (<
                                              (BoxInt_proj_0 @x3)
                                              (BoxInt_proj_0
                                               (FStar.List.Tot.Base.length uu___1009 @x0 @x2))))
                                            ;; def=FStar.List.Pure.Properties.fst(163,52-163,64); use=FStar.List.Pure.Properties.fst(203,25-203,26)
                                            (or
                                             label_12
                                             ;; def=FStar.List.Pure.Properties.fst(163,52-163,64); use=FStar.List.Pure.Properties.fst(203,25-203,26)
                                             (<
                                              (BoxInt_proj_0 @x3)
                                              (BoxInt_proj_0
                                               (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96
                                                 uu___1009
                                                 @x0
                                                 @x1
                                                 @x2))
                                               ;; def=FStar.List.Pure.Properties.fst(163,46-195,31); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                               (= @x3 @x15))
                                              ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(203,2-203,21)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 Prims.unit)
                                                  (let
                                                    ((@lb17
                                                      (FStar.List.Tot.Base.split3
                                                       uu___1009
                                                       @x0
                                                       @x1
                                                       @x3)))
                                                   ;; def=FStar.List.Pure.Properties.fst(168,8-168,30); use=FStar.List.Pure.Properties.fst(203,2-203,21)
                                                   (=
                                                    @x1
                                                    (FStar.List.Tot.Base.append
                                                     uu___1009
                                                     @x0
                                                     (FStar.Pervasives.Native.Mktuple3_@_1 @lb17)
                                                     (Prims.Cons
                                                      uu___1009
                                                      @x0
                                                      (FStar.Pervasives.Native.Mktuple3_@_2 @lb17)
                                                      (FStar.Pervasives.Native.Mktuple3_@_3 @lb17))))))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                 (and
                                                  (implies
                                                   ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(204,25-204,26)
                                                   (and
                                                    ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(204,25-204,26)
                                                    (<
                                                     (BoxInt_proj_0 @x3)
                                                     (BoxInt_proj_0
                                                      (FStar.List.Tot.Base.length uu___1009 @x0 @x1)))
                                                    ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(204,25-204,26)
                                                    (<
                                                     (BoxInt_proj_0 @x3)
                                                     (BoxInt_proj_0
                                                      (FStar.List.Tot.Base.length uu___1009 @x0 @x2))))
                                                   ;; def=FStar.List.Pure.Properties.fst(163,52-163,64); use=FStar.List.Pure.Properties.fst(204,25-204,26)
                                                   (or
                                                    label_13
                                                    ;; def=FStar.List.Pure.Properties.fst(163,52-163,64); use=FStar.List.Pure.Properties.fst(204,25-204,26)
                                                    (<
                                                     (BoxInt_proj_0 @x3)
                                                     (BoxInt_proj_0
                                                      (FStar.List.Tot.Base.length uu___1009 @x0 @x2)))))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                  (forall ((@x17 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x17
                                                       (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96
                                                        uu___1009
                                                        @x0
                                                        @x1
                                                        @x2))
                                                      ;; def=FStar.List.Pure.Properties.fst(163,46-195,31); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                      (= @x3 @x17))
                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(204,2-204,21)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x18 Prims.unit)
                                                         (let
                                                           ((@lb19
                                                             (FStar.List.Tot.Base.split3
                                                              uu___1009
                                                              @x0
                                                              @x2
                                                              @x3)))
                                                          ;; def=FStar.List.Pure.Properties.fst(168,8-168,30); use=FStar.List.Pure.Properties.fst(204,2-204,21)
                                                          (=
                                                           @x2
                                                           (FStar.List.Tot.Base.append
                                                            uu___1009
                                                            @x0
                                                            (FStar.Pervasives.Native.Mktuple3_@_1
                                                             @lb19)
                                                            (Prims.Cons
                                                             uu___1009
                                                             @x0
                                                             (FStar.Pervasives.Native.Mktuple3_@_2
                                                              @lb19)
                                                             (FStar.Pervasives.Native.Mktuple3_@_3
                                                              @lb19))))))
                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                        (and
                                                         (implies
                                                          ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(205,25-205,26)
                                                          (and
                                                           ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(205,25-205,26)
                                                           (<
                                                            (BoxInt_proj_0 @x3)
                                                            (BoxInt_proj_0
                                                             (FStar.List.Tot.Base.length
                                                              uu___1009
                                                              @x0
                                                              @x1)))
                                                           ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(205,25-205,26)
                                                           (<
                                                            (BoxInt_proj_0 @x3)
                                                            (BoxInt_proj_0
                                                             (FStar.List.Tot.Base.length
                                                              uu___1009
                                                              @x0
                                                              @x2))))
                                                          ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(205,25-205,26)
                                                          (or
                                                           label_14
                                                           ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(205,25-205,26)
                                                           (<
                                                            (BoxInt_proj_0 @x3)
                                                            (BoxInt_proj_0
                                                             (FStar.List.Tot.Base.length
                                                              uu___1009
                                                              @x0
                                                              @x1)))))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                         (forall ((@x19 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x19
                                                              (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96
                                                               uu___1009
                                                               @x0
                                                               @x1
                                                               @x2))
                                                             ;; def=FStar.List.Pure.Properties.fst(183,46-195,31); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                             (= @x3 @x19))
                                                            ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(205,2-205,21)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x20 Prims.unit)
                                                                (let
                                                                  ((@lb21
                                                                    (FStar.List.Tot.Base.split3
                                                                     uu___1009
                                                                     @x0
                                                                     @x1
                                                                     @x3)))
                                                                 ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(205,2-205,21)
                                                                 (and
                                                                  ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(205,2-205,21)
                                                                  (=
                                                                   (FStar.List.Tot.Base.length
                                                                    uu___1009
                                                                    @x0
                                                                    (FStar.Pervasives.Native.Mktuple3_@_1
                                                                     @lb21))
                                                                   @x3)
                                                                  ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(205,2-205,21)
                                                                  (=
                                                                   (FStar.List.Tot.Base.length
                                                                    uu___1009
                                                                    @x0
                                                                    (FStar.Pervasives.Native.Mktuple3_@_3
                                                                     @lb21))
                                                                   (Prims.op_Subtraction
                                                                    (Prims.op_Subtraction
                                                                     (FStar.List.Tot.Base.length
                                                                      uu___1009
                                                                      @x0
                                                                      @x1)
                                                                     @x3)
                                                                    (BoxInt 1))))))
                                                               ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                               (and
                                                                (implies
                                                                 ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(206,25-206,26)
                                                                 (and
                                                                  ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(206,25-206,26)
                                                                  (<
                                                                   (BoxInt_proj_0 @x3)
                                                                   (BoxInt_proj_0
                                                                    (FStar.List.Tot.Base.length
                                                                     uu___1009
                                                                     @x0
                                                                     @x1)))
                                                                  ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(206,25-206,26)
                                                                  (<
                                                                   (BoxInt_proj_0 @x3)
                                                                   (BoxInt_proj_0
                                                                    (FStar.List.Tot.Base.length
                                                                     uu___1009
                                                                     @x0
                                                                     @x2))))
                                                                 ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(206,25-206,26)
                                                                 (or
                                                                  label_15
                                                                  ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(206,25-206,26)
                                                                  (<
                                                                   (BoxInt_proj_0 @x3)
                                                                   (BoxInt_proj_0
                                                                    (FStar.List.Tot.Base.length
                                                                     uu___1009
                                                                     @x0
                                                                     @x2)))))
                                                                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                (forall ((@x21 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x21
                                                                     (Tm_refine_e1caa79ad07a91cb0bb18b57b71c5e96
                                                                      uu___1009
                                                                      @x0
                                                                      @x1
                                                                      @x2))
                                                                    ;; def=FStar.List.Pure.Properties.fst(183,46-195,31); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                    (= @x3 @x21))
                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(206,2-206,21)
                                                                   (forall ((@x22 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x22 Prims.unit)
                                                                       (let
                                                                         ((@lb23
                                                                           (FStar.List.Tot.Base.split3
                                                                            uu___1009
                                                                            @x0
                                                                            @x2
                                                                            @x3)))
                                                                        ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(206,2-206,21)
                                                                        (and
                                                                         ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(206,2-206,21)
                                                                         (=
                                                                          (FStar.List.Tot.Base.length
                                                                           uu___1009
                                                                           @x0
                                                                           (FStar.Pervasives.Native.Mktuple3_@_1
                                                                            @lb23))
                                                                          @x3)
                                                                         ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(206,2-206,21)
                                                                         (=
                                                                          (FStar.List.Tot.Base.length
                                                                           uu___1009
                                                                           @x0
                                                                           (FStar.Pervasives.Native.Mktuple3_@_3
                                                                            @lb23))
                                                                          (Prims.op_Subtraction
                                                                           (Prims.op_Subtraction
                                                                            (FStar.List.Tot.Base.length
                                                                             uu___1009
                                                                             @x0
                                                                             @x2)
                                                                            @x3)
                                                                           (BoxInt 1))))))
                                                                      ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(207,2-207,15)
                                                                      (forall ((@x23 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x23 Prims.unit)
                                                                          ;; def=FStar.List.Tot.Properties.fsti(131,17-131,48); use=FStar.List.Pure.Properties.fst(207,2-207,15)
                                                                          (=
                                                                           (FStar.List.Tot.Base.op_At
                                                                            uu___1009
                                                                            @x0
                                                                            @x7
                                                                            (Prims.Cons
                                                                             uu___1009
                                                                             @x0
                                                                             @x8
                                                                             @x9))
                                                                           (FStar.List.Tot.Base.op_At
                                                                            uu___1009
                                                                            @x0
                                                                            (FStar.List.Tot.Base.op_At
                                                                             uu___1009
                                                                             @x0
                                                                             @x7
                                                                             (Prims.Cons
                                                                              uu___1009
                                                                              @x0
                                                                              @x8
                                                                              (Prims.Nil
                                                                               uu___1009
                                                                               @x0)))
                                                                            @x9)))
                                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(208,2-208,15)
                                                                         (forall ((@x24 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x24
                                                                              Prims.unit)
                                                                             ;; def=FStar.List.Tot.Properties.fsti(131,17-131,48); use=FStar.List.Pure.Properties.fst(208,2-208,15)
                                                                             (=
                                                                              (FStar.List.Tot.Base.op_At
                                                                               uu___1009
                                                                               @x0
                                                                               @x12
                                                                               (Prims.Cons
                                                                                uu___1009
                                                                                @x0
                                                                                @x13
                                                                                @x14))
                                                                              (FStar.List.Tot.Base.op_At
                                                                               uu___1009
                                                                               @x0
                                                                               (FStar.List.Tot.Base.op_At
                                                                                uu___1009
                                                                                @x0
                                                                                @x12
                                                                                (Prims.Cons
                                                                                 uu___1009
                                                                                 @x0
                                                                                 @x13
                                                                                 (Prims.Nil
                                                                                  uu___1009
                                                                                  @x0)))
                                                                               @x14)))
                                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                            (and
                                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(211,23-211,28)
                                                                             (or
                                                                              label_16
                                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(211,23-211,28)
                                                                              (>=
                                                                               (BoxInt_proj_0
                                                                                (Prims.op_Addition
                                                                                 @x3
                                                                                 (BoxInt 1)))
                                                                               (BoxInt_proj_0
                                                                                (BoxInt 0))))
                                                                             ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                             (forall ((@x25 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x25
                                                                                  Prims.nat)
                                                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                 (=
                                                                                  @x25
                                                                                  (Prims.op_Addition
                                                                                   @x3
                                                                                   (BoxInt 1))))
                                                                                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                (forall
                                                                                  ((@x26 Term))
                                                                                 (! (implies
                                                                                   (and
                                                                                    (HasType
                                                                                     @x26
                                                                                     (FStar.Pervasives.Native.tuple2
                                                                                      uu___1009
                                                                                      uu___1009
                                                                                      (Prims.list
                                                                                       uu___1009
                                                                                       @x0)
                                                                                      (Prims.list
                                                                                       uu___1009
                                                                                       @x0)))
                                                                                    ;; def=FStar.List.Pure.Properties.fst(211,6-211,31); use=FStar.List.Pure.Properties.fst(211,6-211,31)
                                                                                    (=
                                                                                     (FStar.List.Tot.Base.splitAt
                                                                                      uu___1009
                                                                                      @x0
                                                                                      (Prims.op_Addition
                                                                                       @x3
                                                                                       (BoxInt 1))
                                                                                      @x1)
                                                                                     @x26))
                                                                                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                   (forall
                                                                                     ((@x27 Term))
                                                                                    (! (implies
                                                                                      (HasType
                                                                                       @x27
                                                                                       (Prims.list
                                                                                        uu___1009
                                                                                        @x0))
                                                                                      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                      (forall
                                                                                        ((@x28 Term))
                                                                                       (! (implies
                                                                                         (and
                                                                                          (HasType
                                                                                           @x28
                                                                                           (Prims.list
                                                                                            uu___1009
                                                                                            @x0))
                                                                                          ;; def=FStar.List.Pure.Properties.fst(211,6-211,12); use=FStar.List.Pure.Properties.fst(211,6-211,12)
                                                                                          (=
                                                                                           @x26
                                                                                           (FStar.Pervasives.Native.Mktuple2
                                                                                            uu___1009
                                                                                            uu___1009
                                                                                            (Prims.list
                                                                                             uu___1009
                                                                                             @x0)
                                                                                            (Prims.list
                                                                                             uu___1009
                                                                                             @x0)
                                                                                            @x27
                                                                                            @x28)))
                                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                         (and
                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(212,23-212,28)
                                                                                          (or
                                                                                           label_17
                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(212,23-212,28)
                                                                                           (>=
                                                                                            (BoxInt_proj_0
                                                                                             (Prims.op_Addition
                                                                                              @x3
                                                                                              (BoxInt
                                                                                               1)))
                                                                                            (BoxInt_proj_0
                                                                                             (BoxInt
                                                                                              0))))
                                                                                          ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                          (forall
                                                                                            ((@x29
                                                                                              Term))
                                                                                           (! (implies
                                                                                             (and
                                                                                              (HasType
                                                                                               @x29
                                                                                               Prims.nat)
                                                                                              ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                              (=
                                                                                               @x29
                                                                                               (Prims.op_Addition
                                                                                                @x3
                                                                                                (BoxInt
                                                                                                 1))))
                                                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                             (forall
                                                                                               ((@x30
                                                                                                 Term))
                                                                                              (! (implies
                                                                                                (and
                                                                                                 (HasType
                                                                                                  @x30
                                                                                                  (FStar.Pervasives.Native.tuple2
                                                                                                   uu___1009
                                                                                                   uu___1009
                                                                                                   (Prims.list
                                                                                                    uu___1009
                                                                                                    @x0)
                                                                                                   (Prims.list
                                                                                                    uu___1009
                                                                                                    @x0)))
                                                                                                 ;; def=FStar.List.Pure.Properties.fst(212,6-212,31); use=FStar.List.Pure.Properties.fst(212,6-212,31)
                                                                                                 (=
                                                                                                  (FStar.List.Tot.Base.splitAt
                                                                                                   uu___1009
                                                                                                   @x0
                                                                                                   (Prims.op_Addition
                                                                                                    @x3
                                                                                                    (BoxInt
                                                                                                     1))
                                                                                                   @x2)
                                                                                                  @x30))
                                                                                                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                (forall
                                                                                                  ((@x31
                                                                                                    Term))
                                                                                                 (! (implies
                                                                                                   (HasType
                                                                                                    @x31
                                                                                                    (Prims.list
                                                                                                     uu___1009
                                                                                                     @x0))
                                                                                                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                   (forall
                                                                                                     ((@x32
                                                                                                       Term))
                                                                                                    (! (implies
                                                                                                      (and
                                                                                                       (HasType
                                                                                                        @x32
                                                                                                        (Prims.list
                                                                                                         uu___1009
                                                                                                         @x0))
                                                                                                       ;; def=FStar.List.Pure.Properties.fst(212,6-212,12); use=FStar.List.Pure.Properties.fst(212,6-212,12)
                                                                                                       (=
                                                                                                        @x30
                                                                                                        (FStar.Pervasives.Native.Mktuple2
                                                                                                         uu___1009
                                                                                                         uu___1009
                                                                                                         (Prims.list
                                                                                                          uu___1009
                                                                                                          @x0)
                                                                                                         (Prims.list
                                                                                                          uu___1009
                                                                                                          @x0)
                                                                                                         @x31
                                                                                                         @x32)))
                                                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                      (and
                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(213,23-213,28)
                                                                                                       (or
                                                                                                        label_18
                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(213,23-213,28)
                                                                                                        (>=
                                                                                                         (BoxInt_proj_0
                                                                                                          (Prims.op_Addition
                                                                                                           @x3
                                                                                                           (BoxInt
                                                                                                            1)))
                                                                                                         (BoxInt_proj_0
                                                                                                          (BoxInt
                                                                                                           0))))
                                                                                                       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                       (forall
                                                                                                         ((@x33
                                                                                                           Term))
                                                                                                        (! (implies
                                                                                                          (and
                                                                                                           (HasType
                                                                                                            @x33
                                                                                                            Prims.nat)
                                                                                                           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                           (=
                                                                                                            @x33
                                                                                                            (Prims.op_Addition
                                                                                                             @x3
                                                                                                             (BoxInt
                                                                                                              1))))
                                                                                                          ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                          (and
                                                                                                           ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                           (or
                                                                                                            label_19
                                                                                                            ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                            (<=
                                                                                                             (BoxInt_proj_0
                                                                                                              (Prims.op_Addition
                                                                                                               @x3
                                                                                                               (BoxInt
                                                                                                                1)))
                                                                                                             (BoxInt_proj_0
                                                                                                              (FStar.List.Tot.Base.length
                                                                                                               uu___1009
                                                                                                               @x0
                                                                                                               @x1))))
                                                                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                           (forall
                                                                                                             ((@x34
                                                                                                               Term))
                                                                                                            (! (implies
                                                                                                              (and
                                                                                                               (HasType
                                                                                                                @x34
                                                                                                                Prims.unit)
                                                                                                               (let
                                                                                                                 ((@lb35
                                                                                                                   (FStar.List.Tot.Base.splitAt
                                                                                                                    uu___1009
                                                                                                                    @x0
                                                                                                                    (Prims.op_Addition
                                                                                                                     @x3
                                                                                                                     (BoxInt
                                                                                                                      1))
                                                                                                                    @x1)))
                                                                                                                ;; def=FStar.List.Pure.Properties.fst(78,14-78,48); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                                (and
                                                                                                                 ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                                 (=
                                                                                                                  (FStar.List.Tot.Base.append
                                                                                                                   uu___1009
                                                                                                                   @x0
                                                                                                                   (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                    @lb35)
                                                                                                                   (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                                    @lb35))
                                                                                                                  @x1)
                                                                                                                 ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(213,2-213,22)
                                                                                                                 (=
                                                                                                                  (FStar.List.Tot.Base.length
                                                                                                                   uu___1009
                                                                                                                   @x0
                                                                                                                   (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                    @lb35))
                                                                                                                  (Prims.op_Addition
                                                                                                                   @x3
                                                                                                                   (BoxInt
                                                                                                                    1))))))
                                                                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                              (and
                                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(214,23-214,28)
                                                                                                               (or
                                                                                                                label_20
                                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(214,23-214,28)
                                                                                                                (>=
                                                                                                                 (BoxInt_proj_0
                                                                                                                  (Prims.op_Addition
                                                                                                                   @x3
                                                                                                                   (BoxInt
                                                                                                                    1)))
                                                                                                                 (BoxInt_proj_0
                                                                                                                  (BoxInt
                                                                                                                   0))))
                                                                                                               ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                               (forall
                                                                                                                 ((@x35
                                                                                                                   Term))
                                                                                                                (! (implies
                                                                                                                  (and
                                                                                                                   (HasType
                                                                                                                    @x35
                                                                                                                    Prims.nat)
                                                                                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                   (=
                                                                                                                    @x35
                                                                                                                    (Prims.op_Addition
                                                                                                                     @x3
                                                                                                                     (BoxInt
                                                                                                                      1))))
                                                                                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                  (and
                                                                                                                   ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                   (or
                                                                                                                    label_21
                                                                                                                    ;; def=FStar.List.Pure.Properties.fst(76,14-76,27); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                    (<=
                                                                                                                     (BoxInt_proj_0
                                                                                                                      (Prims.op_Addition
                                                                                                                       @x3
                                                                                                                       (BoxInt
                                                                                                                        1)))
                                                                                                                     (BoxInt_proj_0
                                                                                                                      (FStar.List.Tot.Base.length
                                                                                                                       uu___1009
                                                                                                                       @x0
                                                                                                                       @x2))))
                                                                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                   (forall
                                                                                                                     ((@x36
                                                                                                                       Term))
                                                                                                                    (! (implies
                                                                                                                      (and
                                                                                                                       (HasType
                                                                                                                        @x36
                                                                                                                        Prims.unit)
                                                                                                                       (let
                                                                                                                         ((@lb37
                                                                                                                           (FStar.List.Tot.Base.splitAt
                                                                                                                            uu___1009
                                                                                                                            @x0
                                                                                                                            (Prims.op_Addition
                                                                                                                             @x3
                                                                                                                             (BoxInt
                                                                                                                              1))
                                                                                                                            @x2)))
                                                                                                                        ;; def=FStar.List.Pure.Properties.fst(78,14-78,48); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                        (and
                                                                                                                         ;; def=FStar.List.Pure.Properties.fst(78,14-78,31); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                         (=
                                                                                                                          (FStar.List.Tot.Base.append
                                                                                                                           uu___1009
                                                                                                                           @x0
                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                            @lb37)
                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                                            @lb37))
                                                                                                                          @x2)
                                                                                                                         ;; def=FStar.List.Pure.Properties.fst(78,35-78,48); use=FStar.List.Pure.Properties.fst(214,2-214,22)
                                                                                                                         (=
                                                                                                                          (FStar.List.Tot.Base.length
                                                                                                                           uu___1009
                                                                                                                           @x0
                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                            @lb37))
                                                                                                                          (Prims.op_Addition
                                                                                                                           @x3
                                                                                                                           (BoxInt
                                                                                                                            1))))))
                                                                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                      (and
                                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(215,17-215,22)
                                                                                                                       (or
                                                                                                                        label_22
                                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(215,17-215,22)
                                                                                                                        (>=
                                                                                                                         (BoxInt_proj_0
                                                                                                                          (Prims.op_Addition
                                                                                                                           @x3
                                                                                                                           (BoxInt
                                                                                                                            1)))
                                                                                                                         (BoxInt_proj_0
                                                                                                                          (BoxInt
                                                                                                                           0))))
                                                                                                                       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                       (forall
                                                                                                                         ((@x37
                                                                                                                           Term))
                                                                                                                        (! (implies
                                                                                                                          (and
                                                                                                                           (HasType
                                                                                                                            @x37
                                                                                                                            Prims.nat)
                                                                                                                           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                           (=
                                                                                                                            @x37
                                                                                                                            (Prims.op_Addition
                                                                                                                             @x3
                                                                                                                             (BoxInt
                                                                                                                              1))))
                                                                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                          (forall
                                                                                                                            ((@x38
                                                                                                                              Term))
                                                                                                                           (! (implies
                                                                                                                             (and
                                                                                                                              (HasType
                                                                                                                               @x38
                                                                                                                               Prims.unit)
                                                                                                                              (let
                                                                                                                                ((@lb39
                                                                                                                                  (FStar.List.Tot.Base.splitAt
                                                                                                                                   uu___1009
                                                                                                                                   @x0
                                                                                                                                   (Prims.op_Addition
                                                                                                                                    @x3
                                                                                                                                    (BoxInt
                                                                                                                                     1))
                                                                                                                                   @x1)))
                                                                                                                               (let
                                                                                                                                 ((@lb40
                                                                                                                                   (Prims.op_LessThan
                                                                                                                                    (FStar.List.Tot.Base.length
                                                                                                                                     uu___1009
                                                                                                                                     @x0
                                                                                                                                     @x1)
                                                                                                                                    (Prims.op_Addition
                                                                                                                                     @x3
                                                                                                                                     (BoxInt
                                                                                                                                      1)))))
                                                                                                                                (ite
                                                                                                                                 (=
                                                                                                                                  @lb40
                                                                                                                                  (BoxBool
                                                                                                                                   true))
                                                                                                                                 ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                                 (and
                                                                                                                                  ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                                  (=
                                                                                                                                   (FStar.List.Tot.Base.length
                                                                                                                                    uu___1009
                                                                                                                                    @x0
                                                                                                                                    (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                                     @lb39))
                                                                                                                                   (FStar.List.Tot.Base.length
                                                                                                                                    uu___1009
                                                                                                                                    @x0
                                                                                                                                    @x1))
                                                                                                                                  ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                                  (=
                                                                                                                                   (FStar.List.Tot.Base.length
                                                                                                                                    uu___1009
                                                                                                                                    @x0
                                                                                                                                    (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                                                     @lb39))
                                                                                                                                   (BoxInt
                                                                                                                                    0)))
                                                                                                                                 ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                                 (and
                                                                                                                                  ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                                  (=
                                                                                                                                   (FStar.List.Tot.Base.length
                                                                                                                                    uu___1009
                                                                                                                                    @x0
                                                                                                                                    (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                                     @lb39))
                                                                                                                                   (Prims.op_Addition
                                                                                                                                    @x3
                                                                                                                                    (BoxInt
                                                                                                                                     1)))
                                                                                                                                  ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(215,2-215,16)
                                                                                                                                  (=
                                                                                                                                   (FStar.List.Tot.Base.length
                                                                                                                                    uu___1009
                                                                                                                                    @x0
                                                                                                                                    (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                                                     @lb39))
                                                                                                                                   (Prims.op_Subtraction
                                                                                                                                    (FStar.List.Tot.Base.length
                                                                                                                                     uu___1009
                                                                                                                                     @x0
                                                                                                                                     @x1)
                                                                                                                                    (Prims.op_Addition
                                                                                                                                     @x3
                                                                                                                                     (BoxInt
                                                                                                                                      1)))))))))
                                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                             (and
                                                                                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(216,17-216,22)
                                                                                                                              (or
                                                                                                                               label_23
                                                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(216,17-216,22)
                                                                                                                               (>=
                                                                                                                                (BoxInt_proj_0
                                                                                                                                 (Prims.op_Addition
                                                                                                                                  @x3
                                                                                                                                  (BoxInt
                                                                                                                                   1)))
                                                                                                                                (BoxInt_proj_0
                                                                                                                                 (BoxInt
                                                                                                                                  0))))
                                                                                                                              ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                              (forall
                                                                                                                                ((@x39
                                                                                                                                  Term))
                                                                                                                               (! (implies
                                                                                                                                 (and
                                                                                                                                  (HasType
                                                                                                                                   @x39
                                                                                                                                   Prims.nat)
                                                                                                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                                  (=
                                                                                                                                   @x39
                                                                                                                                   (Prims.op_Addition
                                                                                                                                    @x3
                                                                                                                                    (BoxInt
                                                                                                                                     1))))
                                                                                                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                 (forall
                                                                                                                                   ((@x40
                                                                                                                                     Term))
                                                                                                                                  (! (implies
                                                                                                                                    (and
                                                                                                                                     (HasType
                                                                                                                                      @x40
                                                                                                                                      Prims.unit)
                                                                                                                                     (let
                                                                                                                                       ((@lb41
                                                                                                                                         (FStar.List.Tot.Base.splitAt
                                                                                                                                          uu___1009
                                                                                                                                          @x0
                                                                                                                                          (Prims.op_Addition
                                                                                                                                           @x3
                                                                                                                                           (BoxInt
                                                                                                                                            1))
                                                                                                                                          @x2)))
                                                                                                                                      (let
                                                                                                                                        ((@lb42
                                                                                                                                          (Prims.op_LessThan
                                                                                                                                           (FStar.List.Tot.Base.length
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            @x2)
                                                                                                                                           (Prims.op_Addition
                                                                                                                                            @x3
                                                                                                                                            (BoxInt
                                                                                                                                             1)))))
                                                                                                                                       (ite
                                                                                                                                        (=
                                                                                                                                         @lb42
                                                                                                                                         (BoxBool
                                                                                                                                          true))
                                                                                                                                        ;; def=FStar.List.Pure.Properties.fst(32,8-32,49); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                        (and
                                                                                                                                         ;; def=FStar.List.Pure.Properties.fst(32,8-32,30); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                         (=
                                                                                                                                          (FStar.List.Tot.Base.length
                                                                                                                                           uu___1009
                                                                                                                                           @x0
                                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                                            @lb41))
                                                                                                                                          (FStar.List.Tot.Base.length
                                                                                                                                           uu___1009
                                                                                                                                           @x0
                                                                                                                                           @x2))
                                                                                                                                         ;; def=FStar.List.Pure.Properties.fst(32,34-32,49); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                         (=
                                                                                                                                          (FStar.List.Tot.Base.length
                                                                                                                                           uu___1009
                                                                                                                                           @x0
                                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                                                            @lb41))
                                                                                                                                          (BoxInt
                                                                                                                                           0)))
                                                                                                                                        ;; def=FStar.List.Pure.Properties.fst(34,8-34,52); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                        (and
                                                                                                                                         ;; def=FStar.List.Pure.Properties.fst(34,8-34,23); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                         (=
                                                                                                                                          (FStar.List.Tot.Base.length
                                                                                                                                           uu___1009
                                                                                                                                           @x0
                                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                                                            @lb41))
                                                                                                                                          (Prims.op_Addition
                                                                                                                                           @x3
                                                                                                                                           (BoxInt
                                                                                                                                            1)))
                                                                                                                                         ;; def=FStar.List.Pure.Properties.fst(34,27-34,52); use=FStar.List.Pure.Properties.fst(216,2-216,16)
                                                                                                                                         (=
                                                                                                                                          (FStar.List.Tot.Base.length
                                                                                                                                           uu___1009
                                                                                                                                           @x0
                                                                                                                                           (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                                                            @lb41))
                                                                                                                                          (Prims.op_Subtraction
                                                                                                                                           (FStar.List.Tot.Base.length
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            @x2)
                                                                                                                                           (Prims.op_Addition
                                                                                                                                            @x3
                                                                                                                                            (BoxInt
                                                                                                                                             1)))))))))
                                                                                                                                    ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                    (and
                                                                                                                                     ;; def=FStar.List.Tot.Properties.fsti(198,13-198,55); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                     (or
                                                                                                                                      label_24
                                                                                                                                      ;; def=FStar.List.Tot.Properties.fsti(198,13-198,55); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                      (=
                                                                                                                                       (FStar.List.Tot.Base.append
                                                                                                                                        uu___1009
                                                                                                                                        @x0
                                                                                                                                        @x27
                                                                                                                                        @x28)
                                                                                                                                       (FStar.List.Tot.Base.append
                                                                                                                                        uu___1009
                                                                                                                                        @x0
                                                                                                                                        (FStar.List.Tot.Base.append
                                                                                                                                         uu___1009
                                                                                                                                         @x0
                                                                                                                                         @x7
                                                                                                                                         (Prims.Cons
                                                                                                                                          uu___1009
                                                                                                                                          @x0
                                                                                                                                          @x8
                                                                                                                                          (Prims.Nil
                                                                                                                                           uu___1009
                                                                                                                                           @x0)))
                                                                                                                                        @x9)))
                                                                                                                                     ;; def=FStar.List.Tot.Properties.fsti(198,59-198,87); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                     (or
                                                                                                                                      label_25
                                                                                                                                      ;; def=FStar.List.Tot.Properties.fsti(198,59-198,87); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                      (=
                                                                                                                                       (FStar.List.Tot.Base.length
                                                                                                                                        uu___1009
                                                                                                                                        @x0
                                                                                                                                        @x27)
                                                                                                                                       (FStar.List.Tot.Base.length
                                                                                                                                        uu___1009
                                                                                                                                        @x0
                                                                                                                                        (FStar.List.Tot.Base.append
                                                                                                                                         uu___1009
                                                                                                                                         @x0
                                                                                                                                         @x7
                                                                                                                                         (Prims.Cons
                                                                                                                                          uu___1009
                                                                                                                                          @x0
                                                                                                                                          @x8
                                                                                                                                          (Prims.Nil
                                                                                                                                           uu___1009
                                                                                                                                           @x0))))))
                                                                                                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                     (forall
                                                                                                                                       ((@x41
                                                                                                                                         Term))
                                                                                                                                      (! (implies
                                                                                                                                        (and
                                                                                                                                         (HasType
                                                                                                                                          @x41
                                                                                                                                          Prims.unit)
                                                                                                                                         ;; def=FStar.List.Tot.Properties.fsti(199,12-199,26); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                         (=
                                                                                                                                          @x27
                                                                                                                                          (FStar.List.Tot.Base.append
                                                                                                                                           uu___1009
                                                                                                                                           @x0
                                                                                                                                           @x7
                                                                                                                                           (Prims.Cons
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            @x8
                                                                                                                                            (Prims.Nil
                                                                                                                                             uu___1009
                                                                                                                                             @x0))))
                                                                                                                                         ;; def=FStar.List.Tot.Properties.fsti(199,30-199,46); use=FStar.List.Pure.Properties.fst(219,2-219,24)
                                                                                                                                         (=
                                                                                                                                          @x28
                                                                                                                                          @x9))
                                                                                                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                        (and
                                                                                                                                         ;; def=FStar.List.Tot.Properties.fsti(198,13-198,55); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                         (or
                                                                                                                                          label_26
                                                                                                                                          ;; def=FStar.List.Tot.Properties.fsti(198,13-198,55); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                          (=
                                                                                                                                           (FStar.List.Tot.Base.append
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            @x31
                                                                                                                                            @x32)
                                                                                                                                           (FStar.List.Tot.Base.append
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            (FStar.List.Tot.Base.append
                                                                                                                                             uu___1009
                                                                                                                                             @x0
                                                                                                                                             @x12
                                                                                                                                             (Prims.Cons
                                                                                                                                              uu___1009
                                                                                                                                              @x0
                                                                                                                                              @x13
                                                                                                                                              (Prims.Nil
                                                                                                                                               uu___1009
                                                                                                                                               @x0)))
                                                                                                                                            @x14)))
                                                                                                                                         ;; def=FStar.List.Tot.Properties.fsti(198,59-198,87); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                         (or
                                                                                                                                          label_27
                                                                                                                                          ;; def=FStar.List.Tot.Properties.fsti(198,59-198,87); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                          (=
                                                                                                                                           (FStar.List.Tot.Base.length
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            @x31)
                                                                                                                                           (FStar.List.Tot.Base.length
                                                                                                                                            uu___1009
                                                                                                                                            @x0
                                                                                                                                            (FStar.List.Tot.Base.append
                                                                                                                                             uu___1009
                                                                                                                                             @x0
                                                                                                                                             @x12
                                                                                                                                             (Prims.Cons
                                                                                                                                              uu___1009
                                                                                                                                              @x0
                                                                                                                                              @x13
                                                                                                                                              (Prims.Nil
                                                                                                                                               uu___1009
                                                                                                                                               @x0))))))
                                                                                                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                         (forall
                                                                                                                                           ((@x42
                                                                                                                                             Term))
                                                                                                                                          (! (implies
                                                                                                                                            (and
                                                                                                                                             (HasType
                                                                                                                                              @x42
                                                                                                                                              Prims.unit)
                                                                                                                                             ;; def=FStar.List.Tot.Properties.fsti(199,12-199,26); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                             (=
                                                                                                                                              @x31
                                                                                                                                              (FStar.List.Tot.Base.append
                                                                                                                                               uu___1009
                                                                                                                                               @x0
                                                                                                                                               @x12
                                                                                                                                               (Prims.Cons
                                                                                                                                                uu___1009
                                                                                                                                                @x0
                                                                                                                                                @x13
                                                                                                                                                (Prims.Nil
                                                                                                                                                 uu___1009
                                                                                                                                                 @x0))))
                                                                                                                                             ;; def=FStar.List.Tot.Properties.fsti(199,30-199,46); use=FStar.List.Pure.Properties.fst(220,2-220,24)
                                                                                                                                             (=
                                                                                                                                              @x32
                                                                                                                                              @x14))
                                                                                                                                            ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                            (and
                                                                                                                                             ;; def=FStar.List.Tot.Properties.fsti(205,13-205,55); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                             (or
                                                                                                                                              label_28
                                                                                                                                              ;; def=FStar.List.Tot.Properties.fsti(205,13-205,55); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                              (=
                                                                                                                                               (FStar.List.Tot.Base.append
                                                                                                                                                uu___1009
                                                                                                                                                @x0
                                                                                                                                                @x7
                                                                                                                                                (Prims.Cons
                                                                                                                                                 uu___1009
                                                                                                                                                 @x0
                                                                                                                                                 @x8
                                                                                                                                                 (Prims.Nil
                                                                                                                                                  uu___1009
                                                                                                                                                  @x0)))
                                                                                                                                               (FStar.List.Tot.Base.append
                                                                                                                                                uu___1009
                                                                                                                                                @x0
                                                                                                                                                @x12
                                                                                                                                                (Prims.Cons
                                                                                                                                                 uu___1009
                                                                                                                                                 @x0
                                                                                                                                                 @x13
                                                                                                                                                 (Prims.Nil
                                                                                                                                                  uu___1009
                                                                                                                                                  @x0)))))
                                                                                                                                             ;; def=FStar.List.Tot.Properties.fsti(205,59-205,89); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                             (or
                                                                                                                                              label_29
                                                                                                                                              ;; def=FStar.List.Tot.Properties.fsti(205,59-205,89); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                              (=
                                                                                                                                               (FStar.List.Tot.Base.length
                                                                                                                                                uu___1009
                                                                                                                                                @x0
                                                                                                                                                (Prims.Cons
                                                                                                                                                 uu___1009
                                                                                                                                                 @x0
                                                                                                                                                 @x8
                                                                                                                                                 (Prims.Nil
                                                                                                                                                  uu___1009
                                                                                                                                                  @x0)))
                                                                                                                                               (FStar.List.Tot.Base.length
                                                                                                                                                uu___1009
                                                                                                                                                @x0
                                                                                                                                                (Prims.Cons
                                                                                                                                                 uu___1009
                                                                                                                                                 @x0
                                                                                                                                                 @x13
                                                                                                                                                 (Prims.Nil
                                                                                                                                                  uu___1009
                                                                                                                                                  @x0)))))
                                                                                                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                             (forall
                                                                                                                                               ((@x43
                                                                                                                                                 Term))
                                                                                                                                              (! (implies
                                                                                                                                                (and
                                                                                                                                                 (HasType
                                                                                                                                                  @x43
                                                                                                                                                  Prims.unit)
                                                                                                                                                 ;; def=FStar.List.Tot.Properties.fsti(206,12-206,26); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                                 (=
                                                                                                                                                  @x7
                                                                                                                                                  @x12)
                                                                                                                                                 ;; def=FStar.List.Tot.Properties.fsti(206,30-206,46); use=FStar.List.Pure.Properties.fst(222,2-222,24)
                                                                                                                                                 (=
                                                                                                                                                  (Prims.Cons
                                                                                                                                                   uu___1009
                                                                                                                                                   @x0
                                                                                                                                                   @x8
                                                                                                                                                   (Prims.Nil
                                                                                                                                                    uu___1009
                                                                                                                                                    @x0))
                                                                                                                                                  (Prims.Cons
                                                                                                                                                   uu___1009
                                                                                                                                                   @x0
                                                                                                                                                   @x13
                                                                                                                                                   (Prims.Nil
                                                                                                                                                    uu___1009
                                                                                                                                                    @x0))))
                                                                                                                                                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                                                (forall
                                                                                                                                                  ((@x44
                                                                                                                                                    Term))
                                                                                                                                                 (! (implies
                                                                                                                                                   (HasType
                                                                                                                                                    @x44
                                                                                                                                                    Prims.unit)
                                                                                                                                                   ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                                                   (Valid
                                                                                                                                                    ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(200,38-224,4)
                                                                                                                                                    (ApplyTT
                                                                                                                                                     @x4
                                                                                                                                                     @x44)))
                                                                                                                                                  :qid
                                                                                                                                                   @query.58)))
                                                                                                                                               :qid
                                                                                                                                                @query.57))))
                                                                                                                                           :qid
                                                                                                                                            @query.56))))
                                                                                                                                       :qid
                                                                                                                                        @query.55))))
                                                                                                                                   :qid
                                                                                                                                    @query.54)))
                                                                                                                                :qid
                                                                                                                                 @query.53))))
                                                                                                                            :qid
                                                                                                                             @query.52)))
                                                                                                                         :qid
                                                                                                                          @query.51))))
                                                                                                                     :qid
                                                                                                                      @query.50))))
                                                                                                                 :qid
                                                                                                                  @query.49))))
                                                                                                             :qid
                                                                                                              @query.48))))
                                                                                                         :qid
                                                                                                          @query.47))))
                                                                                                     :qid
                                                                                                      @query.46)))
                                                                                                  :qid
                                                                                                   @query.45)))
                                                                                               :qid
                                                                                                @query.44)))
                                                                                            :qid
                                                                                             @query.43))))
                                                                                        :qid
                                                                                         @query.42)))
                                                                                     :qid @query.41)))
                                                                                  :qid @query.40)))
                                                                               :qid @query.39))))
                                                                           :qid @query.38)))
                                                                        :qid @query.37)))
                                                                     :qid @query.36)))
                                                                  :qid @query.35))))
                                                              :qid @query.34)))
                                                           :qid @query.33))))
                                                       :qid @query.32)))
                                                    :qid @query.31))))
                                                :qid @query.30)))
                                             :qid @query.29))))
                                         :qid @query.28)))
                                      :qid @query.27)))
                                   :qid @query.26)))
                                :qid @query.25)))
                             :qid @query.24))))
                         :qid @query.23)))
                      :qid @query.22)))
                   :qid @query.21)))
                :qid @query.20)))
             :qid @query.19))))
         :qid @query.17))))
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
(echo "label_29")
(echo "label_28")
(echo "label_27")
(echo "label_26")
(echo "label_25")
(echo "label_24")
(echo "label_23")
(echo "label_22")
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_on_same_leftprefix, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.unsnoc (Universe Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Tm_refine_ad19d4e5d45babbd9c988fd76538d83c (Universe Term) Term)
; Equation for FStar.List.Tot.Base.unsnoc
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(483,4-483,10); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.unsnoc @u0 @x1 @x2)
     (let
       ((@lb3
         (FStar.List.Tot.Base.splitAt
          @u0
          @x1
          (Prims.op_Subtraction (FStar.List.Tot.Base.length @u0 @x1 @x2) (BoxInt 1))
          @x2)))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       (Prims.list @u0 @x1)
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (FStar.List.Tot.Base.hd @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))))
    :pattern ((FStar.List.Tot.Base.unsnoc @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.unsnoc))
  :named equation_FStar.List.Tot.Base.unsnoc))
; haseq for Tm_refine_ad19d4e5d45babbd9c988fd76538d83c
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1))))
    :qid haseqTm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named haseqTm_refine_ad19d4e5d45babbd9c988fd76538d83c))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; refinement_interpretation
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Tot.Base.fst(483,4-483,10)
      (> (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named refinement_interpretation_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; refinement kinding
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named refinement_kinding_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(483,4-483,10); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.unsnoc @u0 @x1 @x2)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) @x1)))
    :pattern ((FStar.List.Tot.Base.unsnoc @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.unsnoc))
  :named typing_FStar.List.Tot.Base.unsnoc))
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
; universe local constant
(declare-fun uu___1177 () Universe)
; t : Type (Type)
(declare-fun x_437e9fc164993d94d65df5717fb13379_1 () Term)
; binder_x_437e9fc164993d94d65df5717fb13379_1
;;; Fact-ids: 
(assert
 (! (HasType x_437e9fc164993d94d65df5717fb13379_1 (Tm_type uu___1177))
  :named binder_x_437e9fc164993d94d65df5717fb13379_1))
; l : Prims.list t (Prims.list t)
(declare-fun x_f38e238660f76bca9ce19e18272e4f6e_2 () Term)
; binder_x_f38e238660f76bca9ce19e18272e4f6e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_f38e238660f76bca9ce19e18272e4f6e_2
   (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
  :named binder_x_f38e238660f76bca9ce19e18272e4f6e_2))
; n : n: Prims.nat{n < FStar.List.Tot.Base.length l} (n: Prims.nat{n < FStar.List.Tot.Base.length l})
(declare-fun x_67c236c2bd3edd41293cc326a114795d_3 () Term)
(declare-fun Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,49-229,70); use=FStar.List.Pure.Properties.fst(229,49-229,70)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2))
  :named refinement_kinding_Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,49-229,70); use=FStar.List.Pure.Properties.fst(229,49-229,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(229,56-229,68)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_437e9fc164993d94d65df5717fb13379_1
         x_f38e238660f76bca9ce19e18272e4f6e_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 @u2)))
    :qid refinement_interpretation_Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2))
  :named refinement_interpretation_Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2))
; haseq for Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,49-229,70); use=FStar.List.Pure.Properties.fst(229,49-229,70)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 @u0))))
    :qid haseqTm_refine_66f20a4841b1b9f555ba9a6e29794bd2))
  :named haseqTm_refine_66f20a4841b1b9f555ba9a6e29794bd2))
; binder_x_67c236c2bd3edd41293cc326a114795d_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_67c236c2bd3edd41293cc326a114795d_3
   (Tm_refine_66f20a4841b1b9f555ba9a6e29794bd2 uu___1177))
  :named binder_x_67c236c2bd3edd41293cc326a114795d_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.lemma_split3_unsnoc (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_split3_unsnoc@tok (Universe) Term)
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
(declare-fun Tm_refine_135c0d82a4d107eec820b7cb1eda7898 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_135c0d82a4d107eec820b7cb1eda7898))
  :named refinement_kinding_Tm_refine_135c0d82a4d107eec820b7cb1eda7898))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(241,9-241,28)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_437e9fc164993d94d65df5717fb13379_1
         (FStar.List.Tot.Base.tl
          @u2
          x_437e9fc164993d94d65df5717fb13379_1
          x_f38e238660f76bca9ce19e18272e4f6e_2))))
      ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
      ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
      (or
       ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_437e9fc164993d94d65df5717fb13379_1)
         (Prims.list @u2 x_437e9fc164993d94d65df5717fb13379_1)
         (FStar.List.Tot.Base.tl
          @u2
          x_437e9fc164993d94d65df5717fb13379_1
          x_f38e238660f76bca9ce19e18272e4f6e_2)
         x_f38e238660f76bca9ce19e18272e4f6e_2))
       ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
       (and
        ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(241,9-241,28)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(241,9-241,28)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_437e9fc164993d94d65df5717fb13379_1)
          (Prims.list @u2 x_437e9fc164993d94d65df5717fb13379_1)
          (FStar.List.Tot.Base.tl
           @u2
           x_437e9fc164993d94d65df5717fb13379_1
           x_f38e238660f76bca9ce19e18272e4f6e_2)
          x_f38e238660f76bca9ce19e18272e4f6e_2))
        ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_67c236c2bd3edd41293cc326a114795d_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 @u2)))
    :qid refinement_interpretation_Tm_refine_135c0d82a4d107eec820b7cb1eda7898))
  :named refinement_interpretation_Tm_refine_135c0d82a4d107eec820b7cb1eda7898))
; haseq for Tm_refine_135c0d82a4d107eec820b7cb1eda7898
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,9-241,28)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 @u0))))
    :qid haseqTm_refine_135c0d82a4d107eec820b7cb1eda7898))
  :named haseqTm_refine_135c0d82a4d107eec820b7cb1eda7898))
; Encoding query formula : (forall (_: Prims.squash (n <> FStar.List.Tot.Base.length l - 1)).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list t & t & Prims.list t).
;       FStar.List.Tot.Base.split3 l n == b ==>
;       (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;           b == (b, b, b) ==>
;           (forall (pure_result: Prims.unit).
;               (let a, _, c = FStar.List.Tot.Base.split3 l n in
;                 FStar.List.Tot.Base.length a = n /\
;                 FStar.List.Tot.Base.length c = FStar.List.Tot.Base.length l - n - 1) ==>
;               FStar.List.Tot.Base.length b > 0 ==>
;               FStar.List.Tot.Base.length l > 0 /\
;               (forall (any_result: Prims.list t).
;                   l == any_result ==>
;                   (forall (any_result: Prims.list t & t).
;                       FStar.List.Tot.Base.unsnoc l == any_result ==>
;                       (forall (b: Prims.list t) (b: t).
;                           any_result == (b, b) ==> FStar.List.Tot.Base.length b > 0)))))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     n <> FStar.List.Tot.Base.length l - 1 /\
;     (forall (pure_result: Prims.unit).
;         (let a, b, c = FStar.List.Tot.Base.split3 l n in
;           FStar.List.Tot.Base.length c > 0 /\
;           (let xs, _ = FStar.List.Tot.Base.unsnoc l in
;             (let ys, _ = FStar.List.Tot.Base.unsnoc c in
;               a @ b :: ys == xs)
;             <:
;             Prims.prop)) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (n == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(n = 0) ==>
;           (forall (b: Prims.int).
;               n == b ==>
;               Cons? l /\
;               (forall (any_result: Prims.list t).
;                   l == any_result ==>
;                   (forall (any_result: Prims.list t).
;                       FStar.List.Tot.Base.tl l == any_result ==>
;                       n - 1 >= 0 /\ n - 1 < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                       (FStar.List.Tot.Base.tl l << l \/ FStar.List.Tot.Base.tl l === l /\ n - 1 << n
;                       ) /\
;                       (forall (return_val:
;                           n:
;                           (n: Prims.nat{n < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l)})
;                             { FStar.List.Tot.Base.tl l << l \/
;                               FStar.List.Tot.Base.tl l === l /\ n << n }).
;                           return_val == n - 1 ==>
;                           n - 1 <> FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) - 1 /\
;                           (forall (pure_result: Prims.unit).
;                               (let a, b, c =
;                                   FStar.List.Tot.Base.split3 (FStar.List.Tot.Base.tl l) (n - 1)
;                                 in
;                                 FStar.List.Tot.Base.length c > 0 /\
;                                 (let xs, _ =
;                                     FStar.List.Tot.Base.unsnoc (FStar.List.Tot.Base.tl l)
;                                   in
;                                   (let ys, _ = FStar.List.Tot.Base.unsnoc c in
;                                     a @ b :: ys == xs)
;                                   <:
;                                   Prims.prop)) ==>
;                               k pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_split3_unsnoc’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
    (forall ((@x0 Term))
     (! (implies
       (HasType
        @x0
        (Prims.squash
         (Prims.b2t
          (Prims.op_disEquality
           Prims.int
           x_67c236c2bd3edd41293cc326a114795d_3
           (Prims.op_Subtraction
            (FStar.List.Tot.Base.length
             uu___1177
             x_437e9fc164993d94d65df5717fb13379_1
             x_f38e238660f76bca9ce19e18272e4f6e_2)
            (BoxInt 1))))))
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple3
             uu___1177
             uu___1177
             uu___1177
             (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
             x_437e9fc164993d94d65df5717fb13379_1
             (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)))
           ;; def=FStar.List.Pure.Properties.fst(233,12-233,32); use=FStar.List.Pure.Properties.fst(239,2-241,41)
           (=
            (FStar.List.Tot.Base.split3
             uu___1177
             x_437e9fc164993d94d65df5717fb13379_1
             x_f38e238660f76bca9ce19e18272e4f6e_2
             x_67c236c2bd3edd41293cc326a114795d_3)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_437e9fc164993d94d65df5717fb13379_1)
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
                    ;; def=FStar.List.Pure.Properties.fst(233,12-233,19); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                    (=
                     @x1
                     (FStar.Pervasives.Native.Mktuple3
                      uu___1177
                      uu___1177
                      uu___1177
                      (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                      x_437e9fc164993d94d65df5717fb13379_1
                      (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                      @x2
                      @x3
                      @x4)))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       (let
                         ((@lb6
                           (FStar.List.Tot.Base.split3
                            uu___1177
                            x_437e9fc164993d94d65df5717fb13379_1
                            x_f38e238660f76bca9ce19e18272e4f6e_2
                            x_67c236c2bd3edd41293cc326a114795d_3)))
                        ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                        (and
                         ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                         (=
                          (FStar.List.Tot.Base.length
                           uu___1177
                           x_437e9fc164993d94d65df5717fb13379_1
                           (FStar.Pervasives.Native.Mktuple3_@_1 @lb6))
                          x_67c236c2bd3edd41293cc326a114795d_3)
                         ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                         (=
                          (FStar.List.Tot.Base.length
                           uu___1177
                           x_437e9fc164993d94d65df5717fb13379_1
                           (FStar.Pervasives.Native.Mktuple3_@_3 @lb6))
                          (Prims.op_Subtraction
                           (Prims.op_Subtraction
                            (FStar.List.Tot.Base.length
                             uu___1177
                             x_437e9fc164993d94d65df5717fb13379_1
                             x_f38e238660f76bca9ce19e18272e4f6e_2)
                            x_67c236c2bd3edd41293cc326a114795d_3)
                           (BoxInt 1)))))
                       ;; def=FStar.List.Pure.Properties.fst(235,8-235,20); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                       (>
                        (BoxInt_proj_0
                         (FStar.List.Tot.Base.length
                          uu___1177
                          x_437e9fc164993d94d65df5717fb13379_1
                          @x4))
                        (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                      (and
                       ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(229,39-229,40)
                       (or
                        label_1
                        ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                        (>
                         (BoxInt_proj_0
                          (FStar.List.Tot.Base.length
                           uu___1177
                           x_437e9fc164993d94d65df5717fb13379_1
                           x_f38e238660f76bca9ce19e18272e4f6e_2))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
                           ;; def=FStar.List.Tot.Base.fst(482,23-482,24); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                           (= x_f38e238660f76bca9ce19e18272e4f6e_2 @x6))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType
                               @x7
                               (FStar.Pervasives.Native.tuple2
                                uu___1177
                                uu___1177
                                (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                                x_437e9fc164993d94d65df5717fb13379_1))
                              ;; def=FStar.List.Pure.Properties.fst(236,14-236,30); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                              (=
                               (FStar.List.Tot.Base.unsnoc
                                uu___1177
                                x_437e9fc164993d94d65df5717fb13379_1
                                x_f38e238660f76bca9ce19e18272e4f6e_2)
                               @x7))
                             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                             (forall ((@x8 Term))
                              (! (implies
                                (HasType
                                 @x8
                                 (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
                                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (and
                                    (HasType @x9 x_437e9fc164993d94d65df5717fb13379_1)
                                    ;; def=FStar.List.Pure.Properties.fst(236,14-236,19); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                                    (=
                                     @x7
                                     (FStar.Pervasives.Native.Mktuple2
                                      uu___1177
                                      uu___1177
                                      (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                                      x_437e9fc164993d94d65df5717fb13379_1
                                      @x8
                                      @x9)))
                                   ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(237,29-237,30)
                                   (or
                                    label_2
                                    ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                                    (>
                                     (BoxInt_proj_0
                                      (FStar.List.Tot.Base.length
                                       uu___1177
                                       x_437e9fc164993d94d65df5717fb13379_1
                                       @x4))
                                     (BoxInt_proj_0 (BoxInt 0)))))
                                  :qid @query.9)))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.List.Pure.Properties.fst(231,14-231,33); use=FStar.List.Pure.Properties.fst(239,2-241,41)
        (not
         (=
          x_67c236c2bd3edd41293cc326a114795d_3
          (Prims.op_Subtraction
           (FStar.List.Tot.Base.length
            uu___1177
            x_437e9fc164993d94d65df5717fb13379_1
            x_f38e238660f76bca9ce19e18272e4f6e_2)
           (BoxInt 1))))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(239,2-241,41)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_3 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.split3
                 uu___1177
                 x_437e9fc164993d94d65df5717fb13379_1
                 x_f38e238660f76bca9ce19e18272e4f6e_2
                 x_67c236c2bd3edd41293cc326a114795d_3)))
             ;; def=FStar.List.Pure.Properties.fst(235,8-238,35); use=FStar.List.Pure.Properties.fst(239,2-241,41)
             (and
              ;; def=FStar.List.Pure.Properties.fst(235,8-235,20); use=FStar.List.Pure.Properties.fst(239,2-241,41)
              (or
               label_4
               ;; def=FStar.List.Pure.Properties.fst(235,8-235,20); use=FStar.List.Pure.Properties.fst(239,2-241,41)
               (>
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___1177
                  x_437e9fc164993d94d65df5717fb13379_1
                  (FStar.Pervasives.Native.Mktuple3_@_3 @lb2)))
                (BoxInt_proj_0 (BoxInt 0))))
              (let
                ((@lb3
                  (FStar.List.Tot.Base.unsnoc
                   uu___1177
                   x_437e9fc164993d94d65df5717fb13379_1
                   x_f38e238660f76bca9ce19e18272e4f6e_2)))
               (let
                 ((@lb4
                   (FStar.List.Tot.Base.unsnoc
                    uu___1177
                    x_437e9fc164993d94d65df5717fb13379_1
                    (FStar.Pervasives.Native.Mktuple3_@_3 @lb2))))
                ;; def=FStar.List.Pure.Properties.fst(238,10-238,34); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                (or
                 label_5
                 ;; def=FStar.List.Pure.Properties.fst(238,10-238,34); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                 (=
                  (FStar.List.Tot.Base.append
                   uu___1177
                   x_437e9fc164993d94d65df5717fb13379_1
                   (FStar.Pervasives.Native.Mktuple3_@_1 @lb2)
                   (Prims.Cons
                    uu___1177
                    x_437e9fc164993d94d65df5717fb13379_1
                    (FStar.Pervasives.Native.Mktuple3_@_2 @lb2)
                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                  (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(239,2-241,41)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(239,2-241,41)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(239,2-241,41)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(239,2-241,41)
             (ApplyTT @x0 @x1)))
          :qid @query.11)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(239,2-241,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(239,2-241,41)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(239,2-241,41)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(239,2-241,41)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(239,2-241,41)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(239,2-241,41)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.13)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(239,2-241,41)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(229,50-240,5); use=FStar.List.Pure.Properties.fst(239,8-240,5)
            (= x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                (ApplyTT @x1 @x2)))
              :qid @query.14)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(239,2-241,41)
            (not
             ;; def=FStar.List.Pure.Properties.fst(229,50-240,5); use=FStar.List.Pure.Properties.fst(239,8-240,5)
             (= x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(239,2-241,41)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.int)
                ;; def=FStar.List.Pure.Properties.fst(229,50-241,5); use=FStar.List.Pure.Properties.fst(239,8-241,5)
                (= x_67c236c2bd3edd41293cc326a114795d_3 @x2))
               ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(239,2-241,41)
               (and
                ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(241,33-241,34)
                (or
                 label_6
                 ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(241,33-241,34)
                 (BoxBool_proj_0
                  (Prims.uu___is_Cons
                   uu___1177
                   x_437e9fc164993d94d65df5717fb13379_1
                   x_f38e238660f76bca9ce19e18272e4f6e_2)))
                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
                    ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                    (= x_f38e238660f76bca9ce19e18272e4f6e_2 @x3))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1))
                       ;; def=FStar.List.Pure.Properties.fst(229,39-241,35); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                       (=
                        (FStar.List.Tot.Base.tl
                         uu___1177
                         x_437e9fc164993d94d65df5717fb13379_1
                         x_f38e238660f76bca9ce19e18272e4f6e_2)
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                       (or
                        label_7
                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                        (>=
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 1)))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                       (or
                        label_8
                        ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                        (<
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 1)))
                         (BoxInt_proj_0
                          (FStar.List.Tot.Base.length
                           uu___1177
                           x_437e9fc164993d94d65df5717fb13379_1
                           (FStar.List.Tot.Base.tl
                            uu___1177
                            x_437e9fc164993d94d65df5717fb13379_1
                            x_f38e238660f76bca9ce19e18272e4f6e_2)))))
                       ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                       (or
                        label_9
                        ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                         (Prims.precedes
                          uu___1177
                          uu___1177
                          (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                          (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                          (FStar.List.Tot.Base.tl
                           uu___1177
                           x_437e9fc164993d94d65df5717fb13379_1
                           x_f38e238660f76bca9ce19e18272e4f6e_2)
                          x_f38e238660f76bca9ce19e18272e4f6e_2))
                        ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                        (and
                         ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                         (Valid
                          ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                          (Prims.op_Equals_Equals_Equals
                           uu___1177
                           (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                           (Prims.list uu___1177 x_437e9fc164993d94d65df5717fb13379_1)
                           (FStar.List.Tot.Base.tl
                            uu___1177
                            x_437e9fc164993d94d65df5717fb13379_1
                            x_f38e238660f76bca9ce19e18272e4f6e_2)
                           x_f38e238660f76bca9ce19e18272e4f6e_2))
                         ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                         (Valid
                          ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(241,36-241,41)
                          (Prims.precedes
                           U_zero
                           U_zero
                           Prims.nat
                           Prims.nat
                           (Prims.op_Subtraction x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 1))
                           x_67c236c2bd3edd41293cc326a114795d_3))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_135c0d82a4d107eec820b7cb1eda7898 uu___1177))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
                           (=
                            @x5
                            (Prims.op_Subtraction x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 1))))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                          (and
                           ;; def=FStar.List.Pure.Properties.fst(231,14-231,33); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                           (or
                            label_10
                            ;; def=FStar.List.Pure.Properties.fst(231,14-231,33); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                            (not
                             (=
                              (Prims.op_Subtraction x_67c236c2bd3edd41293cc326a114795d_3 (BoxInt 1))
                              (Prims.op_Subtraction
                               (FStar.List.Tot.Base.length
                                uu___1177
                                x_437e9fc164993d94d65df5717fb13379_1
                                (FStar.List.Tot.Base.tl
                                 uu___1177
                                 x_437e9fc164993d94d65df5717fb13379_1
                                 x_f38e238660f76bca9ce19e18272e4f6e_2))
                               (BoxInt 1)))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.unit)
                               (let
                                 ((@lb7
                                   (FStar.List.Tot.Base.split3
                                    uu___1177
                                    x_437e9fc164993d94d65df5717fb13379_1
                                    (FStar.List.Tot.Base.tl
                                     uu___1177
                                     x_437e9fc164993d94d65df5717fb13379_1
                                     x_f38e238660f76bca9ce19e18272e4f6e_2)
                                    (Prims.op_Subtraction
                                     x_67c236c2bd3edd41293cc326a114795d_3
                                     (BoxInt 1)))))
                                ;; def=FStar.List.Pure.Properties.fst(235,8-238,35); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                                (and
                                 ;; def=FStar.List.Pure.Properties.fst(235,8-235,20); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                                 (>
                                  (BoxInt_proj_0
                                   (FStar.List.Tot.Base.length
                                    uu___1177
                                    x_437e9fc164993d94d65df5717fb13379_1
                                    (FStar.Pervasives.Native.Mktuple3_@_3 @lb7)))
                                  (BoxInt_proj_0 (BoxInt 0)))
                                 (let
                                   ((@lb8
                                     (FStar.List.Tot.Base.unsnoc
                                      uu___1177
                                      x_437e9fc164993d94d65df5717fb13379_1
                                      (FStar.List.Tot.Base.tl
                                       uu___1177
                                       x_437e9fc164993d94d65df5717fb13379_1
                                       x_f38e238660f76bca9ce19e18272e4f6e_2))))
                                  (let
                                    ((@lb9
                                      (FStar.List.Tot.Base.unsnoc
                                       uu___1177
                                       x_437e9fc164993d94d65df5717fb13379_1
                                       (FStar.Pervasives.Native.Mktuple3_@_3 @lb7))))
                                   ;; def=FStar.List.Pure.Properties.fst(238,10-238,34); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                                   (=
                                    (FStar.List.Tot.Base.append
                                     uu___1177
                                     x_437e9fc164993d94d65df5717fb13379_1
                                     (FStar.Pervasives.Native.Mktuple3_@_1 @lb7)
                                     (Prims.Cons
                                      uu___1177
                                      x_437e9fc164993d94d65df5717fb13379_1
                                      (FStar.Pervasives.Native.Mktuple3_@_2 @lb7)
                                      (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)))
                                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))))))
                              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(241,9-241,28)
                               (ApplyTT @x1 @x6)))
                             :qid @query.19))))
                         :qid @query.18))))
                     :qid @query.17)))
                  :qid @query.16))))
              :qid @query.15)))))
         :qid @query.12)))
      :qid @query.10))))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_unsnoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1177 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_805f6f38e1c1309078c611fa1e5d6871 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(229,39-241,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named refinement_kinding_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(229,39-241,41)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(229,56-229,68)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))
      ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(229,39-241,41)
      ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(229,39-241,41)
      (or
       ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
        (Prims.precedes @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x5) @x4 @x6))
       ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(229,39-241,41)
       (and
        ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(229,39-229,40)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(229,39-229,40)
         (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x5) @x4 @x6))
        ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(239,2-241,41)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named refinement_interpretation_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
; haseq for Tm_refine_805f6f38e1c1309078c611fa1e5d6871
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(229,39-241,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named haseqTm_refine_805f6f38e1c1309078c611fa1e5d6871))


; Encoding query formula : forall (t: Type)
;   (l: Prims.list t)
;   (n: Prims.nat{n < FStar.List.Tot.Base.length l})
;   (t: Type)
;   (l: Prims.list t)
;   (n: (n: Prims.nat{n < FStar.List.Tot.Base.length l}){l << l \/ l === l /\ n << n})
;   (_: Prims.squash (n <> FStar.List.Tot.Base.length l - 1)).
;   (* - Could not prove post-condition *)
;   (n < FStar.List.Tot.Base.length l /\ (l << l \/ l === l /\ n << n) ==>
;     n < FStar.List.Tot.Base.length l) /\
;   (forall (any_result:
;       n: (n: Prims.nat{n < FStar.List.Tot.Base.length l}){l << l \/ l === l /\ n << n}).
;       n == any_result ==>
;       (forall (any_result: Prims.list t & t & Prims.list t).
;           FStar.List.Tot.Base.split3 l n == any_result ==>
;           (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;               any_result == (b, b, b) ==>
;               (n < FStar.List.Tot.Base.length l /\ (l << l \/ l === l /\ n << n) ==>
;                 n < FStar.List.Tot.Base.length l) /\
;               (forall (any_result:
;                   n: (n: Prims.nat{n < FStar.List.Tot.Base.length l}){l << l \/ l === l /\ n << n}).
;                   n == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       (let a, _, c = FStar.List.Tot.Base.split3 l n in
;                         FStar.List.Tot.Base.length a = n /\
;                         FStar.List.Tot.Base.length c = FStar.List.Tot.Base.length l - n - 1) ==>
;                       FStar.List.Tot.Base.length b > 0 ==>
;                       FStar.List.Tot.Base.length l > 0 /\
;                       (forall (any_result: Prims.list t).
;                           l == any_result ==>
;                           (forall (any_result: Prims.list t & t).
;                               FStar.List.Tot.Base.unsnoc l == any_result ==>
;                               (forall (b: Prims.list t) (b: t).
;                                   any_result == (b, b) ==> FStar.List.Tot.Base.length b > 0))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_split3_unsnoc’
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
   ;; def=FStar.List.Pure.Properties.fst(229,0-241,41); use=FStar.List.Pure.Properties.fst(229,0-241,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1177))
       (HasType @x1 (Prims.list uu___1177 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___1177 @x0 @x1))
       (HasType @x3 (Tm_type uu___1177))
       (HasType @x4 (Prims.list uu___1177 @x3))
       (HasType @x5 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___1177 @x3 @x4 @x0 @x1 @x2))
       (HasType
        @x6
        (Prims.squash
         (Prims.b2t
          (Prims.op_disEquality
           Prims.int
           @x5
           (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___1177 @x3 @x4) (BoxInt 1)))))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(232,13-238,36)
      (and
       (implies
        ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
        (and
         ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(233,31-233,32)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1177 @x3 @x4)))
         ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
         ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
         (or
          ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
           (Prims.precedes
            uu___1177
            uu___1177
            (Prims.list uu___1177 @x3)
            (Prims.list uu___1177 @x0)
            @x4
            @x1))
          ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
          (and
           ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(233,31-233,32)
           (Valid
            ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(233,31-233,32)
            (Prims.op_Equals_Equals_Equals
             uu___1177
             (Prims.list uu___1177 @x3)
             (Prims.list uu___1177 @x0)
             @x4
             @x1))
           ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
           (Valid
            ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(233,31-233,32)
            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x2)))))
        ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(233,31-233,32)
        (or
         label_1
         ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(233,31-233,32)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1177 @x3 @x4)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(232,13-238,36)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___1177 @x3 @x4 @x0 @x1 @x2))
           ;; def=FStar.List.Tot.Base.fst(491,35-491,36); use=FStar.List.Pure.Properties.fst(232,13-238,36)
           (= @x5 @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(232,13-238,36)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType
               @x8
               (FStar.Pervasives.Native.tuple3
                uu___1177
                uu___1177
                uu___1177
                (Prims.list uu___1177 @x3)
                @x3
                (Prims.list uu___1177 @x3)))
              ;; def=FStar.List.Pure.Properties.fst(233,12-233,32); use=FStar.List.Pure.Properties.fst(233,12-233,32)
              (= (FStar.List.Tot.Base.split3 uu___1177 @x3 @x4 @x5) @x8))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(232,13-238,36)
             (forall ((@x9 Term))
              (! (implies
                (HasType @x9 (Prims.list uu___1177 @x3))
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(232,13-238,36)
                (forall ((@x10 Term))
                 (! (implies
                   (HasType @x10 @x3)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(232,13-238,36)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType @x11 (Prims.list uu___1177 @x3))
                       ;; def=FStar.List.Pure.Properties.fst(233,12-233,19); use=FStar.List.Pure.Properties.fst(233,12-233,19)
                       (=
                        @x8
                        (FStar.Pervasives.Native.Mktuple3
                         uu___1177
                         uu___1177
                         uu___1177
                         (Prims.list uu___1177 @x3)
                         @x3
                         (Prims.list uu___1177 @x3)
                         @x9
                         @x10
                         @x11)))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(232,13-238,36)
                      (and
                       (implies
                        ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                        (and
                         ;; def=FStar.List.Pure.Properties.fst(229,56-229,68); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                         (<
                          (BoxInt_proj_0 @x5)
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1177 @x3 @x4)))
                         ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                         ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                         (or
                          ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                          (Valid
                           ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                           (Prims.precedes
                            uu___1177
                            uu___1177
                            (Prims.list uu___1177 @x3)
                            (Prims.list uu___1177 @x0)
                            @x4
                            @x1))
                          ;; def=FStar.List.Pure.Properties.fst(229,39-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                          (and
                           ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                           (Valid
                            ;; def=FStar.List.Pure.Properties.fst(229,39-229,40); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                            (Prims.op_Equals_Equals_Equals
                             uu___1177
                             (Prims.list uu___1177 @x3)
                             (Prims.list uu___1177 @x0)
                             @x4
                             @x1))
                           ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                           (Valid
                            ;; def=FStar.List.Pure.Properties.fst(239,2-241,41); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x2)))))
                        ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                        (or
                         label_2
                         ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(234,30-234,31)
                         (<
                          (BoxInt_proj_0 @x5)
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1177 @x3 @x4)))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(232,13-238,36)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType
                            @x12
                            (Tm_refine_805f6f38e1c1309078c611fa1e5d6871
                             uu___1177
                             @x3
                             @x4
                             @x0
                             @x1
                             @x2))
                           ;; def=FStar.List.Pure.Properties.fst(183,46-229,51); use=FStar.List.Pure.Properties.fst(232,13-238,36)
                           (= @x5 @x12))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(234,8-234,27)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType @x13 Prims.unit)
                              (let ((@lb14 (FStar.List.Tot.Base.split3 uu___1177 @x3 @x4 @x5)))
                               ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(234,8-234,27)
                               (and
                                ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(234,8-234,27)
                                (=
                                 (FStar.List.Tot.Base.length
                                  uu___1177
                                  @x3
                                  (FStar.Pervasives.Native.Mktuple3_@_1 @lb14))
                                 @x5)
                                ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(234,8-234,27)
                                (=
                                 (FStar.List.Tot.Base.length
                                  uu___1177
                                  @x3
                                  (FStar.Pervasives.Native.Mktuple3_@_3 @lb14))
                                 (Prims.op_Subtraction
                                  (Prims.op_Subtraction
                                   (FStar.List.Tot.Base.length uu___1177 @x3 @x4)
                                   @x5)
                                  (BoxInt 1)))))
                              ;; def=FStar.List.Pure.Properties.fst(235,8-235,20); use=FStar.List.Pure.Properties.fst(235,8-235,20)
                              (>
                               (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1177 @x3 @x11))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(235,8-238,35)
                             (and
                              ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(236,29-236,30)
                              (or
                               label_3
                               ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(236,29-236,30)
                               (>
                                (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1177 @x3 @x4))
                                (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(235,8-238,35)
                              (forall ((@x14 Term))
                               (! (implies
                                 (and
                                  (HasType @x14 (Prims.list uu___1177 @x3))
                                  ;; def=FStar.List.Tot.Base.fst(482,23-482,24); use=FStar.List.Pure.Properties.fst(235,8-238,35)
                                  (= @x4 @x14))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(235,8-238,35)
                                 (forall ((@x15 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x15
                                      (FStar.Pervasives.Native.tuple2
                                       uu___1177
                                       uu___1177
                                       (Prims.list uu___1177 @x3)
                                       @x3))
                                     ;; def=FStar.List.Pure.Properties.fst(236,14-236,30); use=FStar.List.Pure.Properties.fst(236,14-236,30)
                                     (= (FStar.List.Tot.Base.unsnoc uu___1177 @x3 @x4) @x15))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(235,8-238,35)
                                    (forall ((@x16 Term))
                                     (! (implies
                                       (HasType @x16 (Prims.list uu___1177 @x3))
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(235,8-238,35)
                                       (forall ((@x17 Term))
                                        (! (implies
                                          (and
                                           (HasType @x17 @x3)
                                           ;; def=FStar.List.Pure.Properties.fst(236,14-236,19); use=FStar.List.Pure.Properties.fst(236,14-236,19)
                                           (=
                                            @x15
                                            (FStar.Pervasives.Native.Mktuple2
                                             uu___1177
                                             uu___1177
                                             (Prims.list uu___1177 @x3)
                                             @x3
                                             @x16
                                             @x17)))
                                          ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(237,29-237,30)
                                          (or
                                           label_4
                                           ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(237,29-237,30)
                                           (>
                                            (BoxInt_proj_0
                                             (FStar.List.Tot.Base.length uu___1177 @x3 @x11))
                                            (BoxInt_proj_0 (BoxInt 0)))))
                                         :qid @query.11)))
                                      :qid @query.10)))
                                   :qid @query.9)))
                                :qid @query.8))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_unsnoc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___621 () Universe)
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


(declare-fun Tm_refine_e1539b9a79abd989c2ae01349dd259d3 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(263,2-263,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e1539b9a79abd989c2ae01349dd259d3 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e1539b9a79abd989c2ae01349dd259d3 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e1539b9a79abd989c2ae01349dd259d3))
  :named refinement_kinding_Tm_refine_e1539b9a79abd989c2ae01349dd259d3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(263,2-263,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e1539b9a79abd989c2ae01349dd259d3 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(263,2-263,28)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))
      ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(263,2-263,28)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e1539b9a79abd989c2ae01349dd259d3 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e1539b9a79abd989c2ae01349dd259d3))
  :named refinement_interpretation_Tm_refine_e1539b9a79abd989c2ae01349dd259d3))
; haseq for Tm_refine_e1539b9a79abd989c2ae01349dd259d3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,29-121,70); use=FStar.List.Pure.Properties.fst(263,2-263,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e1539b9a79abd989c2ae01349dd259d3 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e1539b9a79abd989c2ae01349dd259d3 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e1539b9a79abd989c2ae01349dd259d3))
  :named haseqTm_refine_e1539b9a79abd989c2ae01349dd259d3))
(declare-fun Tm_refine_0798f514f659af4d5c1006b9c1f544c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,71-121,86); use=FStar.List.Pure.Properties.fst(263,2-263,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
  :named refinement_kinding_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,71-121,86); use=FStar.List.Pure.Properties.fst(263,2-263,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(263,2-263,28)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
  :named refinement_interpretation_Tm_refine_0798f514f659af4d5c1006b9c1f544c5))
; haseq for Tm_refine_0798f514f659af4d5c1006b9c1f544c5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(121,71-121,86); use=FStar.List.Pure.Properties.fst(263,2-263,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0798f514f659af4d5c1006b9c1f544c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0798f514f659af4d5c1006b9c1f544c5))
  :named haseqTm_refine_0798f514f659af4d5c1006b9c1f544c5))

; Encoding query formula : forall (t: Type) (l: Prims.list t) (i: Prims.nat{i < FStar.List.Tot.Base.length l}).
;   (forall (_: Prims.squash (i <> FStar.List.Tot.Base.length l - 1)).
;       (* - Could not prove post-condition *)
;       FStar.List.Tot.Base.length l > 0 /\
;       (forall (any_result: Prims.list t).
;           l == any_result ==>
;           (forall (any_result: Prims.list t & t).
;               FStar.List.Tot.Base.unsnoc l == any_result ==>
;               (forall (b: Prims.list t) (b: t).
;                   any_result == (b, b) ==>
;                   i < FStar.List.Tot.Base.length b ==>
;                   (forall (b: Prims.list t & t & Prims.list t).
;                       FStar.List.Tot.Base.split3 l i == b ==>
;                       (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;                           b == (b, b, b) ==>
;                           i < FStar.List.Tot.Base.length l ==> i < FStar.List.Tot.Base.length b)))))
;   ) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       i <> FStar.List.Tot.Base.length l - 1 /\
;       (forall (pure_result: Prims.unit).
;           (let xs, _ = FStar.List.Tot.Base.unsnoc l in
;             i < FStar.List.Tot.Base.length xs /\
;             (let a0, b0, _ = FStar.List.Tot.Base.split3 l i in
;               (let a1, b1, _ = FStar.List.Tot.Base.split3 xs i in
;                 a0 == a1 /\ b0 == b1)
;               <:
;               Prims.prop)) ==>
;           p pure_result) ==>
;       FStar.List.Tot.Base.length l > 0 /\
;       (forall (any_result: Prims.list t).
;           l == any_result ==>
;           (forall (any_result: Prims.list t & t).
;               FStar.List.Tot.Base.unsnoc l == any_result ==>
;               (forall (b: Prims.list t) (b: t).
;                   any_result == (b, b) ==>
;                   FStar.List.Tot.Base.length l > 0 /\
;                   (forall (any_result: Prims.list t).
;                       l == any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           FStar.List.Tot.Base.length (FStar.Pervasives.Native.fst (FStar.List.Tot.Base.unsnoc
;                                     l)) ==
;                           FStar.List.Tot.Base.length l - 1 ==>
;                           (forall (b: Prims.list t & t & Prims.list t).
;                               FStar.List.Tot.Base.split3 l i == b ==>
;                               (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;                                   b == (b, b, b) ==>
;                                   (i < FStar.List.Tot.Base.length l ==>
;                                     i < FStar.List.Tot.Base.length b) /\
;                                   (forall (any_result:
;                                       i: Prims.nat{i < FStar.List.Tot.Base.length l}).
;                                       i == any_result ==>
;                                       (forall (any_result: Prims.list t & t & Prims.list t).
;                                           FStar.List.Tot.Base.split3 b i == any_result ==>
;                                           (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;                                               any_result == (b, b, b) ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length
;                                                         b)
;                                                     b ==
;                                                   (b,
;                                                   []) ==>
;                                                   FStar.List.Tot.Base.length b <=
;                                                   FStar.List.Tot.Base.length b /\
;                                                   FStar.List.Tot.Base.length b <=
;                                                   FStar.List.Tot.Base.length l /\
;                                                   (forall (return_val:
;                                                       i:
;                                                       Prims.nat
;                                                         { i <= FStar.List.Tot.Base.length b /\
;                                                           i <= FStar.List.Tot.Base.length l }).
;                                                       return_val == FStar.List.Tot.Base.length b ==>
;                                                       i + 1 >= 0 /\
;                                                       i + 1 <= FStar.List.Tot.Base.length b /\
;                                                       (forall (return_val:
;                                                           j:
;                                                           Prims.nat
;                                                             {j <= FStar.List.Tot.Base.length b}).
;                                                           return_val == i + 1 ==>
;                                                           FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                                                 (FStar.List.Tot.Base.length b)
;                                                                 b) ==
;                                                           FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                                                 (FStar.List.Tot.Base.length b)
;                                                                 l) /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                                                     (i + 1)
;                                                                     b) ==
;                                                               FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                                                     (i + 1)
;                                                                     l) ==>
;                                                               (i < FStar.List.Tot.Base.length l ==>
;                                                                 i < FStar.List.Tot.Base.length l /\
;                                                                 i < FStar.List.Tot.Base.length b) /\
;                                                               (forall (any_result:
;                                                                   i:
;                                                                   Prims.nat
;                                                                     { i <
;                                                                       FStar.List.Tot.Base.length l })
;                                                                 .
;                                                                   i == any_result ==>
;                                                                   FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                                                         (i + 1)
;                                                                         l) ==
;                                                                   FStar.Pervasives.Native.fst (FStar.List.Tot.Base.splitAt
;                                                                         (i + 1)
;                                                                         b) /\
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       (let a1, b1, _ =
;                                                                           FStar.List.Tot.Base.split3
;                                                                             l
;                                                                             i
;                                                                         in
;                                                                         (let a2, b2, _ =
;                                                                             FStar.List.Tot.Base.split3
;                                                                               b
;                                                                               i
;                                                                           in
;                                                                           a1 == a2 /\ b1 == b2)
;                                                                         <:
;                                                                         Prims.prop) ==>
;                                                                       p pure_result)))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_unsnoc_split3’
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
       (HasType @x0 (Tm_type uu___621))
       (HasType @x1 (Prims.list uu___621 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___621 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.List.Pure.Properties.fst(254,37-265,40); use=FStar.List.Pure.Properties.fst(254,37-265,40)
       (forall ((@x3 Term))
        (! (implies
          (HasType
           @x3
           (Prims.squash
            (Prims.b2t
             (Prims.op_disEquality
              Prims.int
              @x2
              (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___621 @x0 @x1) (BoxInt 1))))))
          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
          (and
           ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(250,27-250,28)
           (or
            label_1
            ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(254,37-265,40)
            (>
             (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___621 @x0 @x1))
             (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Prims.list uu___621 @x0))
               ;; def=FStar.List.Tot.Base.fst(482,23-482,24); use=FStar.List.Pure.Properties.fst(254,37-265,40)
               (= @x1 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType
                   @x5
                   (FStar.Pervasives.Native.tuple2 uu___621 uu___621 (Prims.list uu___621 @x0) @x0))
                  ;; def=FStar.List.Pure.Properties.fst(250,12-250,28); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                  (= (FStar.List.Tot.Base.unsnoc uu___621 @x0 @x1) @x5))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Prims.list uu___621 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 @x0)
                        ;; def=FStar.List.Pure.Properties.fst(250,12-250,17); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                        (=
                         @x5
                         (FStar.Pervasives.Native.Mktuple2
                          uu___621
                          uu___621
                          (Prims.list uu___621 @x0)
                          @x0
                          @x6
                          @x7))
                        ;; def=FStar.List.Pure.Properties.fst(251,8-251,21); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                        (<
                         (BoxInt_proj_0 @x2)
                         (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___621 @x0 @x6))))
                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType
                            @x8
                            (FStar.Pervasives.Native.tuple3
                             uu___621
                             uu___621
                             uu___621
                             (Prims.list uu___621 @x0)
                             @x0
                             (Prims.list uu___621 @x0)))
                           ;; def=FStar.List.Pure.Properties.fst(252,16-252,39); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                           (= (FStar.List.Tot.Base.split3 uu___621 @x0 @x1 @x2) @x8))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 (Prims.list uu___621 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                             (forall ((@x10 Term))
                              (! (implies
                                (HasType @x10 @x0)
                                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (Prims.list uu___621 @x0))
                                    ;; def=FStar.List.Pure.Properties.fst(252,16-252,26); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                    (=
                                     @x8
                                     (FStar.Pervasives.Native.Mktuple3
                                      uu___621
                                      uu___621
                                      uu___621
                                      (Prims.list uu___621 @x0)
                                      @x0
                                      (Prims.list uu___621 @x0)
                                      @x9
                                      @x10
                                      @x11))
                                    ;; def=FStar.List.Pure.Properties.fst(246,52-246,64); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                    (<
                                     (BoxInt_proj_0 @x2)
                                     (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___621 @x0 @x1))))
                                   ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(253,39-253,40)
                                   (or
                                    label_2
                                    ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                    (<
                                     (BoxInt_proj_0 @x2)
                                     (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___621 @x0 @x6)))))
                                  :qid @query.9)))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.List.Pure.Properties.fst(248,14-248,33); use=FStar.List.Pure.Properties.fst(254,37-265,40)
           (not
            (= @x2 (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___621 @x0 @x1) (BoxInt 1))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(254,37-265,40)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_3 (HasType @x4 Prims.unit))
               (let ((@lb5 (FStar.List.Tot.Base.unsnoc uu___621 @x0 @x1)))
                ;; def=FStar.List.Pure.Properties.fst(251,8-254,33); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                (and
                 ;; def=FStar.List.Pure.Properties.fst(251,8-251,21); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                 (or
                  label_4
                  ;; def=FStar.List.Pure.Properties.fst(251,8-251,21); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                  (<
                   (BoxInt_proj_0 @x2)
                   (BoxInt_proj_0
                    (FStar.List.Tot.Base.length
                     uu___621
                     @x0
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))))
                 (let ((@lb6 (FStar.List.Tot.Base.split3 uu___621 @x0 @x1 @x2)))
                  (let
                    ((@lb7
                      (FStar.List.Tot.Base.split3
                       uu___621
                       @x0
                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)
                       @x2)))
                   ;; def=FStar.List.Pure.Properties.fst(254,12-254,32); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                   (and
                    ;; def=FStar.List.Pure.Properties.fst(254,12-254,20); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                    (or
                     label_5
                     ;; def=FStar.List.Pure.Properties.fst(254,12-254,20); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                     (=
                      (FStar.Pervasives.Native.Mktuple3_@_1 @lb6)
                      (FStar.Pervasives.Native.Mktuple3_@_1 @lb7)))
                    ;; def=FStar.List.Pure.Properties.fst(254,24-254,32); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                    (or
                     label_6
                     ;; def=FStar.List.Pure.Properties.fst(254,24-254,32); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                     (=
                      (FStar.Pervasives.Native.Mktuple3_@_2 @lb6)
                      (FStar.Pervasives.Native.Mktuple3_@_2 @lb7)))))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(254,37-265,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(254,37-265,40)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(254,37-265,40)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                (ApplyTT @x3 @x4)))
             :qid @query.11)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
          (and
           ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(255,21-255,22)
           (or
            label_7
            ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Pure.Properties.fst(255,21-255,22)
            (>
             (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___621 @x0 @x1))
             (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Prims.list uu___621 @x0))
               ;; def=FStar.List.Tot.Base.fst(482,23-482,24); use=FStar.List.Pure.Properties.fst(254,37-265,40)
               (= @x1 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType
                   @x5
                   (FStar.Pervasives.Native.tuple2 uu___621 uu___621 (Prims.list uu___621 @x0) @x0))
                  ;; def=FStar.List.Pure.Properties.fst(255,6-255,22); use=FStar.List.Pure.Properties.fst(255,6-255,22)
                  (= (FStar.List.Tot.Base.unsnoc uu___621 @x0 @x1) @x5))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Prims.list uu___621 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 @x0)
                        ;; def=FStar.List.Pure.Properties.fst(255,6-255,11); use=FStar.List.Pure.Properties.fst(255,6-255,11)
                        (=
                         @x5
                         (FStar.Pervasives.Native.Mktuple2
                          uu___621
                          uu___621
                          (Prims.list uu___621 @x0)
                          @x0
                          @x6
                          @x7)))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                       (and
                        ;; def=FStar.List.Tot.Properties.fsti(294,45-294,57); use=FStar.List.Pure.Properties.fst(256,22-256,23)
                        (or
                         label_8
                         ;; def=FStar.List.Tot.Properties.fsti(294,45-294,57); use=FStar.List.Pure.Properties.fst(256,22-256,23)
                         (>
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___621 @x0 @x1))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (Prims.list uu___621 @x0))
                            ;; def=FStar.List.Tot.Properties.fsti(294,36-294,37); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                            (= @x1 @x8))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(256,2-256,21)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=FStar.List.Tot.Properties.fsti(296,13-296,54); use=FStar.List.Pure.Properties.fst(256,2-256,21)
                               (=
                                (FStar.List.Tot.Base.length
                                 uu___621
                                 @x0
                                 (FStar.Pervasives.Native.fst
                                  uu___621
                                  uu___621
                                  (Prims.list uu___621 @x0)
                                  @x0
                                  (FStar.List.Tot.Base.unsnoc uu___621 @x0 @x1)))
                                (Prims.op_Subtraction
                                 (FStar.List.Tot.Base.length uu___621 @x0 @x1)
                                 (BoxInt 1))))
                              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x10
                                   (FStar.Pervasives.Native.tuple3
                                    uu___621
                                    uu___621
                                    uu___621
                                    (Prims.list uu___621 @x0)
                                    @x0
                                    (Prims.list uu___621 @x0)))
                                  ;; def=FStar.List.Pure.Properties.fst(257,6-257,29); use=FStar.List.Pure.Properties.fst(257,6-257,29)
                                  (= (FStar.List.Tot.Base.split3 uu___621 @x0 @x1 @x2) @x10))
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (HasType @x11 (Prims.list uu___621 @x0))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (HasType @x12 @x0)
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType @x13 (Prims.list uu___621 @x0))
                                           ;; def=FStar.List.Pure.Properties.fst(257,6-257,16); use=FStar.List.Pure.Properties.fst(257,6-257,16)
                                           (=
                                            @x10
                                            (FStar.Pervasives.Native.Mktuple3
                                             uu___621
                                             uu___621
                                             uu___621
                                             (Prims.list uu___621 @x0)
                                             @x0
                                             (Prims.list uu___621 @x0)
                                             @x11
                                             @x12
                                             @x13)))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                          (and
                                           (implies
                                            ;; def=FStar.List.Pure.Properties.fst(246,52-246,64); use=FStar.List.Pure.Properties.fst(258,29-258,30)
                                            (<
                                             (BoxInt_proj_0 @x2)
                                             (BoxInt_proj_0
                                              (FStar.List.Tot.Base.length uu___621 @x0 @x1)))
                                            ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(258,29-258,30)
                                            (or
                                             label_9
                                             ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(258,29-258,30)
                                             (<
                                              (BoxInt_proj_0 @x2)
                                              (BoxInt_proj_0
                                               (FStar.List.Tot.Base.length uu___621 @x0 @x6)))))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x14
                                                (Tm_refine_f3a1334d3b10190c1395939660b6a4d8
                                                 uu___621
                                                 @x0
                                                 @x1))
                                               ;; def=FStar.List.Tot.Base.fst(491,35-491,36); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                               (= @x2 @x14))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x15
                                                   (FStar.Pervasives.Native.tuple3
                                                    uu___621
                                                    uu___621
                                                    uu___621
                                                    (Prims.list uu___621 @x0)
                                                    @x0
                                                    (Prims.list uu___621 @x0)))
                                                  ;; def=FStar.List.Pure.Properties.fst(258,6-258,30); use=FStar.List.Pure.Properties.fst(258,6-258,30)
                                                  (=
                                                   (FStar.List.Tot.Base.split3 uu___621 @x0 @x6 @x2)
                                                   @x15))
                                                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                 (forall ((@x16 Term))
                                                  (! (implies
                                                    (HasType @x16 (Prims.list uu___621 @x0))
                                                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                    (forall ((@x17 Term))
                                                     (! (implies
                                                       (HasType @x17 @x0)
                                                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                       (forall ((@x18 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x18 (Prims.list uu___621 @x0))
                                                           ;; def=FStar.List.Pure.Properties.fst(258,6-258,16); use=FStar.List.Pure.Properties.fst(258,6-258,16)
                                                           (=
                                                            @x15
                                                            (FStar.Pervasives.Native.Mktuple3
                                                             uu___621
                                                             uu___621
                                                             uu___621
                                                             (Prims.list uu___621 @x0)
                                                             @x0
                                                             (Prims.list uu___621 @x0)
                                                             @x16
                                                             @x17
                                                             @x18)))
                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(259,2-259,22)
                                                          (forall ((@x19 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x19 Prims.unit)
                                                              ;; def=FStar.List.Pure.Properties.fst(65,35-65,68); use=FStar.List.Pure.Properties.fst(259,2-259,22)
                                                              (=
                                                               (FStar.List.Tot.Base.splitAt
                                                                uu___621
                                                                @x0
                                                                (FStar.List.Tot.Base.length
                                                                 uu___621
                                                                 @x0
                                                                 @x6)
                                                                @x6)
                                                               (FStar.Pervasives.Native.Mktuple2
                                                                uu___621
                                                                uu___621
                                                                (Prims.list uu___621 @x0)
                                                                (Prims.list uu___621 @x0)
                                                                @x6
                                                                (Prims.Nil uu___621 @x0))))
                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                             (and
                                                              ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(263,34-263,45)
                                                              (or
                                                               label_10
                                                               ;; def=FStar.List.Pure.Properties.fst(121,36-121,50); use=FStar.List.Pure.Properties.fst(263,34-263,45)
                                                               (<=
                                                                (BoxInt_proj_0
                                                                 (FStar.List.Tot.Base.length
                                                                  uu___621
                                                                  @x0
                                                                  @x6))
                                                                (BoxInt_proj_0
                                                                 (FStar.List.Tot.Base.length
                                                                  uu___621
                                                                  @x0
                                                                  @x6))))
                                                              ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(263,34-263,45)
                                                              (or
                                                               label_11
                                                               ;; def=FStar.List.Pure.Properties.fst(121,54-121,68); use=FStar.List.Pure.Properties.fst(263,34-263,45)
                                                               (<=
                                                                (BoxInt_proj_0
                                                                 (FStar.List.Tot.Base.length
                                                                  uu___621
                                                                  @x0
                                                                  @x6))
                                                                (BoxInt_proj_0
                                                                 (FStar.List.Tot.Base.length
                                                                  uu___621
                                                                  @x0
                                                                  @x1))))
                                                              ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                              (forall ((@x20 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x20
                                                                   (Tm_refine_e1539b9a79abd989c2ae01349dd259d3
                                                                    uu___621
                                                                    @x0
                                                                    @x6
                                                                    @x1))
                                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                  (=
                                                                   @x20
                                                                   (FStar.List.Tot.Base.length
                                                                    uu___621
                                                                    @x0
                                                                    @x6)))
                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                 (and
                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(263,46-263,51)
                                                                  (or
                                                                   label_12
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(263,46-263,51)
                                                                   (>=
                                                                    (BoxInt_proj_0
                                                                     (Prims.op_Addition
                                                                      @x2
                                                                      (BoxInt 1)))
                                                                    (BoxInt_proj_0 (BoxInt 0))))
                                                                  ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(263,46-263,51)
                                                                  (or
                                                                   label_13
                                                                   ;; def=FStar.List.Pure.Properties.fst(121,78-121,84); use=FStar.List.Pure.Properties.fst(263,46-263,51)
                                                                   (<=
                                                                    (BoxInt_proj_0
                                                                     (Prims.op_Addition
                                                                      @x2
                                                                      (BoxInt 1)))
                                                                    (BoxInt_proj_0
                                                                     (FStar.List.Tot.Base.length
                                                                      uu___621
                                                                      @x0
                                                                      @x6))))
                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                  (forall ((@x21 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x21
                                                                       (Tm_refine_0798f514f659af4d5c1006b9c1f544c5
                                                                        uu___621
                                                                        @x0
                                                                        @x6))
                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                      (=
                                                                       @x21
                                                                       (Prims.op_Addition
                                                                        @x2
                                                                        (BoxInt 1))))
                                                                     ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(263,2-263,28)
                                                                     (and
                                                                      ;; def=FStar.List.Pure.Properties.fst(123,14-123,56); use=FStar.List.Pure.Properties.fst(263,2-263,28)
                                                                      (or
                                                                       label_14
                                                                       ;; def=FStar.List.Pure.Properties.fst(123,14-123,56); use=FStar.List.Pure.Properties.fst(263,2-263,28)
                                                                       (=
                                                                        (FStar.Pervasives.Native.fst
                                                                         uu___621
                                                                         uu___621
                                                                         (Prims.list uu___621 @x0)
                                                                         (Prims.list uu___621 @x0)
                                                                         (FStar.List.Tot.Base.splitAt
                                                                          uu___621
                                                                          @x0
                                                                          (FStar.List.Tot.Base.length
                                                                           uu___621
                                                                           @x0
                                                                           @x6)
                                                                          @x6))
                                                                        (FStar.Pervasives.Native.fst
                                                                         uu___621
                                                                         uu___621
                                                                         (Prims.list uu___621 @x0)
                                                                         (Prims.list uu___621 @x0)
                                                                         (FStar.List.Tot.Base.splitAt
                                                                          uu___621
                                                                          @x0
                                                                          (FStar.List.Tot.Base.length
                                                                           uu___621
                                                                           @x0
                                                                           @x6)
                                                                          @x1))))
                                                                      ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(263,2-263,28)
                                                                      (forall ((@x22 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x22 Prims.unit)
                                                                          ;; def=FStar.List.Pure.Properties.fst(124,13-124,55); use=FStar.List.Pure.Properties.fst(263,2-263,28)
                                                                          (=
                                                                           (FStar.Pervasives.Native.fst
                                                                            uu___621
                                                                            uu___621
                                                                            (Prims.list uu___621 @x0)
                                                                            (Prims.list uu___621 @x0)
                                                                            (FStar.List.Tot.Base.splitAt
                                                                             uu___621
                                                                             @x0
                                                                             (Prims.op_Addition
                                                                              @x2
                                                                              (BoxInt 1))
                                                                             @x6))
                                                                           (FStar.Pervasives.Native.fst
                                                                            uu___621
                                                                            uu___621
                                                                            (Prims.list uu___621 @x0)
                                                                            (Prims.list uu___621 @x0)
                                                                            (FStar.List.Tot.Base.splitAt
                                                                             uu___621
                                                                             @x0
                                                                             (Prims.op_Addition
                                                                              @x2
                                                                              (BoxInt 1))
                                                                             @x1))))
                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                         (and
                                                                          (implies
                                                                           ;; def=FStar.List.Pure.Properties.fst(246,52-246,64); use=FStar.List.Pure.Properties.fst(265,39-265,40)
                                                                           (<
                                                                            (BoxInt_proj_0 @x2)
                                                                            (BoxInt_proj_0
                                                                             (FStar.List.Tot.Base.length
                                                                              uu___621
                                                                              @x0
                                                                              @x1)))
                                                                           ;; def=FStar.List.Pure.Properties.fst(195,36-195,66); use=FStar.List.Pure.Properties.fst(265,39-265,40)
                                                                           (and
                                                                            ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(265,39-265,40)
                                                                            (or
                                                                             label_15
                                                                             ;; def=FStar.List.Pure.Properties.fst(195,36-195,49); use=FStar.List.Pure.Properties.fst(265,39-265,40)
                                                                             (<
                                                                              (BoxInt_proj_0 @x2)
                                                                              (BoxInt_proj_0
                                                                               (FStar.List.Tot.Base.length
                                                                                uu___621
                                                                                @x0
                                                                                @x1))))
                                                                            ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(265,39-265,40)
                                                                            (or
                                                                             label_16
                                                                             ;; def=FStar.List.Pure.Properties.fst(195,53-195,66); use=FStar.List.Pure.Properties.fst(265,39-265,40)
                                                                             (<
                                                                              (BoxInt_proj_0 @x2)
                                                                              (BoxInt_proj_0
                                                                               (FStar.List.Tot.Base.length
                                                                                uu___621
                                                                                @x0
                                                                                @x6))))))
                                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                          (forall ((@x23 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x23
                                                                               (Tm_refine_f3a1334d3b10190c1395939660b6a4d8
                                                                                uu___621
                                                                                @x0
                                                                                @x1))
                                                                              ;; def=FStar.List.Pure.Properties.fst(195,30-246,47); use=FStar.List.Pure.Properties.fst(254,37-265,40)
                                                                              (= @x2 @x23))
                                                                             ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                             (and
                                                                              ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                              (or
                                                                               label_17
                                                                               ;; def=FStar.List.Pure.Properties.fst(197,14-197,64); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                               (=
                                                                                (FStar.Pervasives.Native.fst
                                                                                 uu___621
                                                                                 uu___621
                                                                                 (Prims.list
                                                                                  uu___621
                                                                                  @x0)
                                                                                 (Prims.list
                                                                                  uu___621
                                                                                  @x0)
                                                                                 (FStar.List.Tot.Base.splitAt
                                                                                  uu___621
                                                                                  @x0
                                                                                  (Prims.op_Addition
                                                                                   @x2
                                                                                   (BoxInt 1))
                                                                                  @x1))
                                                                                (FStar.Pervasives.Native.fst
                                                                                 uu___621
                                                                                 uu___621
                                                                                 (Prims.list
                                                                                  uu___621
                                                                                  @x0)
                                                                                 (Prims.list
                                                                                  uu___621
                                                                                  @x0)
                                                                                 (FStar.List.Tot.Base.splitAt
                                                                                  uu___621
                                                                                  @x0
                                                                                  (Prims.op_Addition
                                                                                   @x2
                                                                                   (BoxInt 1))
                                                                                  @x6))))
                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                              (forall ((@x24 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x24
                                                                                   Prims.unit)
                                                                                  (let
                                                                                    ((@lb25
                                                                                      (FStar.List.Tot.Base.split3
                                                                                       uu___621
                                                                                       @x0
                                                                                       @x1
                                                                                       @x2)))
                                                                                   (let
                                                                                     ((@lb26
                                                                                       (FStar.List.Tot.Base.split3
                                                                                        uu___621
                                                                                        @x0
                                                                                        @x6
                                                                                        @x2)))
                                                                                    ;; def=FStar.List.Pure.Properties.fst(200,14-200,34); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                                    (and
                                                                                     ;; def=FStar.List.Pure.Properties.fst(200,14-200,22); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                                     (=
                                                                                      (FStar.Pervasives.Native.Mktuple3_@_1
                                                                                       @lb25)
                                                                                      (FStar.Pervasives.Native.Mktuple3_@_1
                                                                                       @lb26))
                                                                                     ;; def=FStar.List.Pure.Properties.fst(200,26-200,34); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                                     (=
                                                                                      (FStar.Pervasives.Native.Mktuple3_@_2
                                                                                       @lb25)
                                                                                      (FStar.Pervasives.Native.Mktuple3_@_2
                                                                                       @lb26))))))
                                                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                                 (Valid
                                                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(265,2-265,33)
                                                                                  (ApplyTT @x3 @x24)))
                                                                                :qid @query.32))))
                                                                            :qid @query.31))))
                                                                        :qid @query.30))))
                                                                    :qid @query.29))))
                                                                :qid @query.28))))
                                                            :qid @query.27)))
                                                         :qid @query.26)))
                                                      :qid @query.25)))
                                                   :qid @query.24)))
                                                :qid @query.23)))
                                             :qid @query.22))))
                                         :qid @query.21)))
                                      :qid @query.20)))
                                   :qid @query.19)))
                                :qid @query.18)))
                             :qid @query.17)))
                          :qid @query.16))))
                      :qid @query.15)))
                   :qid @query.14)))
                :qid @query.13)))
             :qid @query.12))))
         :qid @query.10))))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_unsnoc_split3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___829 () Universe)
; t : Type (Type)
(declare-fun x_d1ea19158fc1e0e5760ed2f0d2557403_1 () Term)
; binder_x_d1ea19158fc1e0e5760ed2f0d2557403_1
;;; Fact-ids: 
(assert
 (! (HasType x_d1ea19158fc1e0e5760ed2f0d2557403_1 (Tm_type uu___829))
  :named binder_x_d1ea19158fc1e0e5760ed2f0d2557403_1))
; l : Prims.list t (Prims.list t)
(declare-fun x_7997c1942868cde28147deb16a47cfe5_2 () Term)
; binder_x_7997c1942868cde28147deb16a47cfe5_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_7997c1942868cde28147deb16a47cfe5_2
   (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1))
  :named binder_x_7997c1942868cde28147deb16a47cfe5_2))
; i : i: Prims.nat{i < FStar.List.Tot.Base.length l} (i: Prims.nat{i < FStar.List.Tot.Base.length l})
(declare-fun x_74db48e782f6b01e1e671e486b277091_3 () Term)
(declare-fun Tm_refine_ed5a7a75008b20dc4377e6372a49f039 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,47-268,68); use=FStar.List.Pure.Properties.fst(268,47-268,68)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed5a7a75008b20dc4377e6372a49f039))
  :named refinement_kinding_Tm_refine_ed5a7a75008b20dc4377e6372a49f039))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,47-268,68); use=FStar.List.Pure.Properties.fst(268,47-268,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(268,54-268,66)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_d1ea19158fc1e0e5760ed2f0d2557403_1
         x_7997c1942868cde28147deb16a47cfe5_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 @u2)))
    :qid refinement_interpretation_Tm_refine_ed5a7a75008b20dc4377e6372a49f039))
  :named refinement_interpretation_Tm_refine_ed5a7a75008b20dc4377e6372a49f039))
; haseq for Tm_refine_ed5a7a75008b20dc4377e6372a49f039
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,47-268,68); use=FStar.List.Pure.Properties.fst(268,47-268,68)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 @u0))))
    :qid haseqTm_refine_ed5a7a75008b20dc4377e6372a49f039))
  :named haseqTm_refine_ed5a7a75008b20dc4377e6372a49f039))
; binder_x_74db48e782f6b01e1e671e486b277091_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_74db48e782f6b01e1e671e486b277091_3
   (Tm_refine_ed5a7a75008b20dc4377e6372a49f039 uu___829))
  :named binder_x_74db48e782f6b01e1e671e486b277091_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Pure.Properties.lemma_split3_r_hd (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Pure.Properties.lemma_split3_r_hd@tok (Universe) Term)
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
 (! ;; def=FStar.List.Pure.Properties.fst(269,2-272,76); use=FStar.List.Pure.Properties.fst(273,2-275,41)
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
(declare-fun Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a))
  :named refinement_kinding_Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(275,9-275,26)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_d1ea19158fc1e0e5760ed2f0d2557403_1
         (FStar.List.Tot.Base.tl
          @u2
          x_d1ea19158fc1e0e5760ed2f0d2557403_1
          x_7997c1942868cde28147deb16a47cfe5_2))))
      ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
      ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
      (or
       ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
         (Prims.list @u2 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
         (FStar.List.Tot.Base.tl
          @u2
          x_d1ea19158fc1e0e5760ed2f0d2557403_1
          x_7997c1942868cde28147deb16a47cfe5_2)
         x_7997c1942868cde28147deb16a47cfe5_2))
       ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
       (and
        ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(275,9-275,26)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(275,9-275,26)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
          (Prims.list @u2 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
          (FStar.List.Tot.Base.tl
           @u2
           x_d1ea19158fc1e0e5760ed2f0d2557403_1
           x_7997c1942868cde28147deb16a47cfe5_2)
          x_7997c1942868cde28147deb16a47cfe5_2))
        ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_74db48e782f6b01e1e671e486b277091_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a @u2)))
    :qid refinement_interpretation_Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a))
  :named refinement_interpretation_Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a))
; haseq for Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,9-275,26)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a @u0))))
    :qid haseqTm_refine_656ee02d29fc8d43e1c17b5c37afeb6a))
  :named haseqTm_refine_656ee02d29fc8d43e1c17b5c37afeb6a))
; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.list t & t & Prims.list t).
;       FStar.List.Tot.Base.split3 l i == b ==>
;       (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;           b == (b, b, b) ==>
;           (forall (pure_result: Prims.unit).
;               (let a, _, c = FStar.List.Tot.Base.split3 l i in
;                 FStar.List.Tot.Base.length a = i /\
;                 FStar.List.Tot.Base.length c = FStar.List.Tot.Base.length l - i - 1) ==>
;               FStar.List.Tot.Base.length b > 0 ==>
;               i + 1 < FStar.List.Tot.Base.length l ==>
;               Cons? b /\
;               (forall (any_result: Prims.list t).
;                   b == any_result ==>
;                   (forall (any_result: t).
;                       FStar.List.Tot.Base.hd b == any_result ==>
;                       i + 1 >= 0 /\ i + 1 < FStar.List.Tot.Base.length l))))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (let _, _, c = FStar.List.Tot.Base.split3 l i in
;           FStar.List.Tot.Base.length c > 0 ==>
;           i + 1 < FStar.List.Tot.Base.length l /\
;           FStar.List.Tot.Base.hd c == FStar.List.Tot.Base.index l (i + 1)) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (i == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(i = 0) ==>
;           (forall (b: Prims.int).
;               i == b ==>
;               Cons? l /\
;               (forall (any_result: Prims.list t).
;                   l == any_result ==>
;                   (forall (any_result: Prims.list t).
;                       FStar.List.Tot.Base.tl l == any_result ==>
;                       i - 1 >= 0 /\ i - 1 < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                       (FStar.List.Tot.Base.tl l << l \/ FStar.List.Tot.Base.tl l === l /\ i - 1 << i
;                       ) /\
;                       (forall (return_val:
;                           i:
;                           (i: Prims.nat{i < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l)})
;                             { FStar.List.Tot.Base.tl l << l \/
;                               FStar.List.Tot.Base.tl l === l /\ i << i }).
;                           return_val == i - 1 ==>
;                           (forall (pure_result: Prims.unit).
;                               (let _, _, c =
;                                   FStar.List.Tot.Base.split3 (FStar.List.Tot.Base.tl l) (i - 1)
;                                 in
;                                 FStar.List.Tot.Base.length c > 0 ==>
;                                 i - 1 + 1 < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                                 FStar.List.Tot.Base.hd c ==
;                                 FStar.List.Tot.Base.index (FStar.List.Tot.Base.tl l) (i - 1 + 1)) ==>
;                               k pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_split3_r_hd’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(273,2-275,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.Pervasives.Native.tuple3
             uu___829
             uu___829
             uu___829
             (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
             x_d1ea19158fc1e0e5760ed2f0d2557403_1
             (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)))
           ;; def=FStar.List.Pure.Properties.fst(270,18-270,38); use=FStar.List.Pure.Properties.fst(273,2-275,41)
           (=
            (FStar.List.Tot.Base.split3
             uu___829
             x_d1ea19158fc1e0e5760ed2f0d2557403_1
             x_7997c1942868cde28147deb16a47cfe5_2
             x_74db48e782f6b01e1e671e486b277091_3)
            @x1))
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(273,2-275,41)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(273,2-275,41)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1))
                    ;; def=FStar.List.Pure.Properties.fst(270,18-270,25); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                    (=
                     @x1
                     (FStar.Pervasives.Native.Mktuple3
                      uu___829
                      uu___829
                      uu___829
                      (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                      x_d1ea19158fc1e0e5760ed2f0d2557403_1
                      (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                      @x2
                      @x3
                      @x4)))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       (let
                         ((@lb6
                           (FStar.List.Tot.Base.split3
                            uu___829
                            x_d1ea19158fc1e0e5760ed2f0d2557403_1
                            x_7997c1942868cde28147deb16a47cfe5_2
                            x_74db48e782f6b01e1e671e486b277091_3)))
                        ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                        (and
                         ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                         (=
                          (FStar.List.Tot.Base.length
                           uu___829
                           x_d1ea19158fc1e0e5760ed2f0d2557403_1
                           (FStar.Pervasives.Native.Mktuple3_@_1 @lb6))
                          x_74db48e782f6b01e1e671e486b277091_3)
                         ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                         (=
                          (FStar.List.Tot.Base.length
                           uu___829
                           x_d1ea19158fc1e0e5760ed2f0d2557403_1
                           (FStar.Pervasives.Native.Mktuple3_@_3 @lb6))
                          (Prims.op_Subtraction
                           (Prims.op_Subtraction
                            (FStar.List.Tot.Base.length
                             uu___829
                             x_d1ea19158fc1e0e5760ed2f0d2557403_1
                             x_7997c1942868cde28147deb16a47cfe5_2)
                            x_74db48e782f6b01e1e671e486b277091_3)
                           (BoxInt 1)))))
                       ;; def=FStar.List.Pure.Properties.fst(272,14-272,26); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                       (>
                        (BoxInt_proj_0
                         (FStar.List.Tot.Base.length
                          uu___829
                          x_d1ea19158fc1e0e5760ed2f0d2557403_1
                          @x4))
                        (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.List.Pure.Properties.fst(272,31-272,47); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                       (<
                        (BoxInt_proj_0
                         (Prims.op_Addition x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))
                        (BoxInt_proj_0
                         (FStar.List.Tot.Base.length
                          uu___829
                          x_d1ea19158fc1e0e5760ed2f0d2557403_1
                          x_7997c1942868cde28147deb16a47cfe5_2))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                      (and
                       ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(272,54-272,55)
                       (or
                        label_1
                        ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                        (BoxBool_proj_0
                         (Prims.uu___is_Cons uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1 @x4)))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1))
                           ;; def=FStar.List.Tot.Base.fst(38,8-38,9); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                           (= @x4 @x6))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType @x7 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                              ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                              (=
                               (FStar.List.Tot.Base.hd
                                uu___829
                                x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                @x4)
                               @x7))
                             ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                             (and
                              ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                              (or
                               label_2
                               ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                               (>=
                                (BoxInt_proj_0
                                 (Prims.op_Addition x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))
                                (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                              (or
                               label_3
                               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                               (<
                                (BoxInt_proj_0
                                 (Prims.op_Addition x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))
                                (BoxInt_proj_0
                                 (FStar.List.Tot.Base.length
                                  uu___829
                                  x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                  x_7997c1942868cde28147deb16a47cfe5_2))))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(273,2-275,41)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_4 (HasType @x1 Prims.unit))
            (let
              ((@lb2
                (FStar.List.Tot.Base.split3
                 uu___829
                 x_d1ea19158fc1e0e5760ed2f0d2557403_1
                 x_7997c1942868cde28147deb16a47cfe5_2
                 x_74db48e782f6b01e1e671e486b277091_3)))
             (implies
              ;; def=FStar.List.Pure.Properties.fst(272,14-272,26); use=FStar.List.Pure.Properties.fst(273,2-275,41)
              (>
               (BoxInt_proj_0
                (FStar.List.Tot.Base.length
                 uu___829
                 x_d1ea19158fc1e0e5760ed2f0d2557403_1
                 (FStar.Pervasives.Native.Mktuple3_@_3 @lb2)))
               (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.List.Pure.Properties.fst(272,31-272,74); use=FStar.List.Pure.Properties.fst(273,2-275,41)
              (and
               ;; def=FStar.List.Pure.Properties.fst(272,31-272,47); use=FStar.List.Pure.Properties.fst(273,2-275,41)
               (or
                label_5
                ;; def=FStar.List.Pure.Properties.fst(272,31-272,47); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                (<
                 (BoxInt_proj_0 (Prims.op_Addition x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))
                 (BoxInt_proj_0
                  (FStar.List.Tot.Base.length
                   uu___829
                   x_d1ea19158fc1e0e5760ed2f0d2557403_1
                   x_7997c1942868cde28147deb16a47cfe5_2))))
               ;; def=FStar.List.Pure.Properties.fst(272,51-272,74); use=FStar.List.Pure.Properties.fst(273,2-275,41)
               (or
                label_6
                ;; def=FStar.List.Pure.Properties.fst(272,51-272,74); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                (=
                 (FStar.List.Tot.Base.hd
                  uu___829
                  x_d1ea19158fc1e0e5760ed2f0d2557403_1
                  (FStar.Pervasives.Native.Mktuple3_@_3 @lb2))
                 (FStar.List.Tot.Base.index
                  uu___829
                  x_d1ea19158fc1e0e5760ed2f0d2557403_1
                  x_7997c1942868cde28147deb16a47cfe5_2
                  (Prims.op_Addition x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))))))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(273,2-275,41)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(273,2-275,41)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(273,2-275,41)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(273,2-275,41)
             (ApplyTT @x0 @x1)))
          :qid @query.9)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(273,2-275,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Properties.fst(273,2-275,41)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(273,2-275,41)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.List.Pure.Properties.fst(273,2-275,41)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(273,2-275,41)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Properties.fst(273,2-275,41)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.11)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.List.Pure.Properties.fst(273,2-275,41)
          (and
           (implies
            ;; def=FStar.List.Pure.Properties.fst(268,48-274,5); use=FStar.List.Pure.Properties.fst(273,8-274,5)
            (= x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                (ApplyTT @x1 @x2)))
              :qid @query.12)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Properties.fst(273,2-275,41)
            (not
             ;; def=FStar.List.Pure.Properties.fst(268,48-274,5); use=FStar.List.Pure.Properties.fst(273,8-274,5)
             (= x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(273,2-275,41)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.int)
                ;; def=FStar.List.Pure.Properties.fst(268,48-275,5); use=FStar.List.Pure.Properties.fst(273,8-275,5)
                (= x_74db48e782f6b01e1e671e486b277091_3 @x2))
               ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(273,2-275,41)
               (and
                ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(275,31-275,32)
                (or
                 label_7
                 ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Pure.Properties.fst(275,31-275,32)
                 (BoxBool_proj_0
                  (Prims.uu___is_Cons
                   uu___829
                   x_d1ea19158fc1e0e5760ed2f0d2557403_1
                   x_7997c1942868cde28147deb16a47cfe5_2)))
                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1))
                    ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                    (= x_7997c1942868cde28147deb16a47cfe5_2 @x3))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1))
                       ;; def=FStar.List.Pure.Properties.fst(268,37-275,33); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                       (=
                        (FStar.List.Tot.Base.tl
                         uu___829
                         x_d1ea19158fc1e0e5760ed2f0d2557403_1
                         x_7997c1942868cde28147deb16a47cfe5_2)
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                       (or
                        label_8
                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                        (>=
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                       (or
                        label_9
                        ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                        (<
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1)))
                         (BoxInt_proj_0
                          (FStar.List.Tot.Base.length
                           uu___829
                           x_d1ea19158fc1e0e5760ed2f0d2557403_1
                           (FStar.List.Tot.Base.tl
                            uu___829
                            x_d1ea19158fc1e0e5760ed2f0d2557403_1
                            x_7997c1942868cde28147deb16a47cfe5_2)))))
                       ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                       (or
                        label_10
                        ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                        (Valid
                         ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                         (Prims.precedes
                          uu___829
                          uu___829
                          (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                          (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                          (FStar.List.Tot.Base.tl
                           uu___829
                           x_d1ea19158fc1e0e5760ed2f0d2557403_1
                           x_7997c1942868cde28147deb16a47cfe5_2)
                          x_7997c1942868cde28147deb16a47cfe5_2))
                        ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                        (and
                         ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                         (Valid
                          ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                          (Prims.op_Equals_Equals_Equals
                           uu___829
                           (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                           (Prims.list uu___829 x_d1ea19158fc1e0e5760ed2f0d2557403_1)
                           (FStar.List.Tot.Base.tl
                            uu___829
                            x_d1ea19158fc1e0e5760ed2f0d2557403_1
                            x_7997c1942868cde28147deb16a47cfe5_2)
                           x_7997c1942868cde28147deb16a47cfe5_2))
                         ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                         (Valid
                          ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(275,34-275,41)
                          (Prims.precedes
                           U_zero
                           U_zero
                           Prims.nat
                           Prims.nat
                           (Prims.op_Subtraction x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1))
                           x_74db48e782f6b01e1e671e486b277091_3))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_656ee02d29fc8d43e1c17b5c37afeb6a uu___829))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
                           (=
                            @x5
                            (Prims.op_Subtraction x_74db48e782f6b01e1e671e486b277091_3 (BoxInt 1))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.unit)
                              (let
                                ((@lb7
                                  (FStar.List.Tot.Base.split3
                                   uu___829
                                   x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                   (FStar.List.Tot.Base.tl
                                    uu___829
                                    x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                    x_7997c1942868cde28147deb16a47cfe5_2)
                                   (Prims.op_Subtraction
                                    x_74db48e782f6b01e1e671e486b277091_3
                                    (BoxInt 1)))))
                               ;; def=FStar.List.Pure.Properties.fst(272,14-272,74); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                               (implies
                                ;; def=FStar.List.Pure.Properties.fst(272,14-272,26); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                                (>
                                 (BoxInt_proj_0
                                  (FStar.List.Tot.Base.length
                                   uu___829
                                   x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                   (FStar.Pervasives.Native.Mktuple3_@_3 @lb7)))
                                 (BoxInt_proj_0 (BoxInt 0)))
                                ;; def=FStar.List.Pure.Properties.fst(272,31-272,74); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                                (and
                                 ;; def=FStar.List.Pure.Properties.fst(272,31-272,47); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                                 (<
                                  (BoxInt_proj_0
                                   (Prims.op_Addition
                                    (Prims.op_Subtraction
                                     x_74db48e782f6b01e1e671e486b277091_3
                                     (BoxInt 1))
                                    (BoxInt 1)))
                                  (BoxInt_proj_0
                                   (FStar.List.Tot.Base.length
                                    uu___829
                                    x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                    (FStar.List.Tot.Base.tl
                                     uu___829
                                     x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                     x_7997c1942868cde28147deb16a47cfe5_2))))
                                 ;; def=FStar.List.Pure.Properties.fst(272,51-272,74); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                                 (=
                                  (FStar.List.Tot.Base.hd
                                   uu___829
                                   x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                   (FStar.Pervasives.Native.Mktuple3_@_3 @lb7))
                                  (FStar.List.Tot.Base.index
                                   uu___829
                                   x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                   (FStar.List.Tot.Base.tl
                                    uu___829
                                    x_d1ea19158fc1e0e5760ed2f0d2557403_1
                                    x_7997c1942868cde28147deb16a47cfe5_2)
                                   (Prims.op_Addition
                                    (Prims.op_Subtraction
                                     x_74db48e782f6b01e1e671e486b277091_3
                                     (BoxInt 1))
                                    (BoxInt 1))))))))
                             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Properties.fst(275,9-275,26)
                              (ApplyTT @x1 @x6)))
                            :qid @query.17)))
                         :qid @query.16))))
                     :qid @query.15)))
                  :qid @query.14))))
              :qid @query.13)))))
         :qid @query.10)))
      :qid @query.8))))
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

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_r_hd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___829 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_805f6f38e1c1309078c611fa1e5d6871 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(268,37-275,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named refinement_kinding_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(268,37-275,41)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(268,54-268,66)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))
      ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(268,37-275,41)
      ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(268,37-275,41)
      (or
       ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
       (Valid
        ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
        (Prims.precedes @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x5) @x4 @x6))
       ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(268,37-275,41)
       (and
        ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(268,37-268,38)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(268,37-268,38)
         (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x5) @x4 @x6))
        ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
        (Valid
         ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(273,2-275,41)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named refinement_interpretation_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
; haseq for Tm_refine_805f6f38e1c1309078c611fa1e5d6871
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(268,37-275,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named haseqTm_refine_805f6f38e1c1309078c611fa1e5d6871))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Properties.fst(269,2-272,76); use=FStar.List.Pure.Properties.fst(269,2-269,7)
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


; Encoding query formula : forall (t: Type)
;   (l: Prims.list t)
;   (i: Prims.nat{i < FStar.List.Tot.Base.length l})
;   (t: Type)
;   (l: Prims.list t)
;   (i: (i: Prims.nat{i < FStar.List.Tot.Base.length l}){l << l \/ l === l /\ i << i})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (i < FStar.List.Tot.Base.length l /\ (l << l \/ l === l /\ i << i) ==>
;     i < FStar.List.Tot.Base.length l) /\
;   (forall (any_result:
;       i: (i: Prims.nat{i < FStar.List.Tot.Base.length l}){l << l \/ l === l /\ i << i}).
;       i == any_result ==>
;       (forall (any_result: Prims.list t & t & Prims.list t).
;           FStar.List.Tot.Base.split3 l i == any_result ==>
;           (forall (b: Prims.list t) (b: t) (b: Prims.list t).
;               any_result == (b, b, b) ==>
;               (i < FStar.List.Tot.Base.length l /\ (l << l \/ l === l /\ i << i) ==>
;                 i < FStar.List.Tot.Base.length l) /\
;               (forall (any_result:
;                   i: (i: Prims.nat{i < FStar.List.Tot.Base.length l}){l << l \/ l === l /\ i << i}).
;                   i == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       (let a, _, c = FStar.List.Tot.Base.split3 l i in
;                         FStar.List.Tot.Base.length a = i /\
;                         FStar.List.Tot.Base.length c = FStar.List.Tot.Base.length l - i - 1) ==>
;                       FStar.List.Tot.Base.length b > 0 ==>
;                       i + 1 < FStar.List.Tot.Base.length l ==>
;                       Cons? b /\
;                       (forall (any_result: Prims.list t).
;                           b == any_result ==>
;                           (forall (any_result: t).
;                               FStar.List.Tot.Base.hd b == any_result ==>
;                               i + 1 >= 0 /\ i + 1 < FStar.List.Tot.Base.length l)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_split3_r_hd’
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
   ;; def=FStar.List.Pure.Properties.fst(268,0-275,41); use=FStar.List.Pure.Properties.fst(268,0-275,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___829))
       (HasType @x1 (Prims.list uu___829 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___829 @x0 @x1))
       (HasType @x3 (Tm_type uu___829))
       (HasType @x4 (Prims.list uu___829 @x3))
       (HasType @x5 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___829 @x3 @x4 @x0 @x1 @x2))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(270,13-272,75)
      (and
       (implies
        ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
        (and
         ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(270,37-270,38)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x4)))
         ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
         ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
         (or
          ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
          (Valid
           ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
           (Prims.precedes
            uu___829
            uu___829
            (Prims.list uu___829 @x3)
            (Prims.list uu___829 @x0)
            @x4
            @x1))
          ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
          (and
           ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(270,37-270,38)
           (Valid
            ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(270,37-270,38)
            (Prims.op_Equals_Equals_Equals
             uu___829
             (Prims.list uu___829 @x3)
             (Prims.list uu___829 @x0)
             @x4
             @x1))
           ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
           (Valid
            ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(270,37-270,38)
            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x2)))))
        ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(270,37-270,38)
        (or
         label_1
         ;; def=FStar.List.Tot.Base.fst(491,41-491,53); use=FStar.List.Pure.Properties.fst(270,37-270,38)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x4)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(270,13-272,75)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___829 @x3 @x4 @x0 @x1 @x2))
           ;; def=FStar.List.Tot.Base.fst(491,35-491,36); use=FStar.List.Pure.Properties.fst(270,13-272,75)
           (= @x5 @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(270,13-272,75)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType
               @x8
               (FStar.Pervasives.Native.tuple3
                uu___829
                uu___829
                uu___829
                (Prims.list uu___829 @x3)
                @x3
                (Prims.list uu___829 @x3)))
              ;; def=FStar.List.Pure.Properties.fst(270,18-270,38); use=FStar.List.Pure.Properties.fst(270,18-270,38)
              (= (FStar.List.Tot.Base.split3 uu___829 @x3 @x4 @x5) @x8))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(270,13-272,75)
             (forall ((@x9 Term))
              (! (implies
                (HasType @x9 (Prims.list uu___829 @x3))
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(270,13-272,75)
                (forall ((@x10 Term))
                 (! (implies
                   (HasType @x10 @x3)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Properties.fst(270,13-272,75)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType @x11 (Prims.list uu___829 @x3))
                       ;; def=FStar.List.Pure.Properties.fst(270,18-270,25); use=FStar.List.Pure.Properties.fst(270,18-270,25)
                       (=
                        @x8
                        (FStar.Pervasives.Native.Mktuple3
                         uu___829
                         uu___829
                         uu___829
                         (Prims.list uu___829 @x3)
                         @x3
                         (Prims.list uu___829 @x3)
                         @x9
                         @x10
                         @x11)))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(270,13-272,75)
                      (and
                       (implies
                        ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                        (and
                         ;; def=FStar.List.Pure.Properties.fst(268,54-268,66); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                         (<
                          (BoxInt_proj_0 @x5)
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x4)))
                         ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                         ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                         (or
                          ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                          (Valid
                           ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                           (Prims.precedes
                            uu___829
                            uu___829
                            (Prims.list uu___829 @x3)
                            (Prims.list uu___829 @x0)
                            @x4
                            @x1))
                          ;; def=FStar.List.Pure.Properties.fst(268,37-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                          (and
                           ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                           (Valid
                            ;; def=FStar.List.Pure.Properties.fst(268,37-268,38); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                            (Prims.op_Equals_Equals_Equals
                             uu___829
                             (Prims.list uu___829 @x3)
                             (Prims.list uu___829 @x0)
                             @x4
                             @x1))
                           ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                           (Valid
                            ;; def=FStar.List.Pure.Properties.fst(273,2-275,41); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x2)))))
                        ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                        (or
                         label_2
                         ;; def=FStar.List.Pure.Properties.fst(183,52-183,64); use=FStar.List.Pure.Properties.fst(271,36-271,37)
                         (<
                          (BoxInt_proj_0 @x5)
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x4)))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(270,13-272,75)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType
                            @x12
                            (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___829 @x3 @x4 @x0 @x1 @x2))
                           ;; def=FStar.List.Pure.Properties.fst(183,46-268,49); use=FStar.List.Pure.Properties.fst(270,13-272,75)
                           (= @x5 @x12))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Properties.fst(271,14-271,33)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType @x13 Prims.unit)
                              (let ((@lb14 (FStar.List.Tot.Base.split3 uu___829 @x3 @x4 @x5)))
                               ;; def=FStar.List.Pure.Properties.fst(188,8-188,51); use=FStar.List.Pure.Properties.fst(271,14-271,33)
                               (and
                                ;; def=FStar.List.Pure.Properties.fst(188,8-188,20); use=FStar.List.Pure.Properties.fst(271,14-271,33)
                                (=
                                 (FStar.List.Tot.Base.length
                                  uu___829
                                  @x3
                                  (FStar.Pervasives.Native.Mktuple3_@_1 @lb14))
                                 @x5)
                                ;; def=FStar.List.Pure.Properties.fst(188,24-188,51); use=FStar.List.Pure.Properties.fst(271,14-271,33)
                                (=
                                 (FStar.List.Tot.Base.length
                                  uu___829
                                  @x3
                                  (FStar.Pervasives.Native.Mktuple3_@_3 @lb14))
                                 (Prims.op_Subtraction
                                  (Prims.op_Subtraction
                                   (FStar.List.Tot.Base.length uu___829 @x3 @x4)
                                   @x5)
                                  (BoxInt 1)))))
                              ;; def=FStar.List.Pure.Properties.fst(272,14-272,26); use=FStar.List.Pure.Properties.fst(272,14-272,26)
                              (>
                               (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x11))
                               (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=FStar.List.Pure.Properties.fst(272,31-272,47); use=FStar.List.Pure.Properties.fst(272,31-272,47)
                              (<
                               (BoxInt_proj_0 (Prims.op_Addition @x5 (BoxInt 1)))
                               (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x4))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Properties.fst(272,31-272,74)
                             (and
                              ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(272,54-272,55)
                              (or
                               label_3
                               ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Pure.Properties.fst(272,54-272,55)
                               (BoxBool_proj_0 (Prims.uu___is_Cons uu___829 @x3 @x11)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(272,31-272,74)
                              (forall ((@x14 Term))
                               (! (implies
                                 (and
                                  (HasType @x14 (Prims.list uu___829 @x3))
                                  ;; def=FStar.List.Tot.Base.fst(38,8-38,9); use=FStar.List.Pure.Properties.fst(272,31-272,74)
                                  (= @x11 @x14))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Properties.fst(272,31-272,74)
                                 (forall ((@x15 Term))
                                  (! (implies
                                    (and
                                     (HasType @x15 @x3)
                                     ;; def=Prims.fst(160,41-160,42); use=FStar.List.Pure.Properties.fst(272,31-272,74)
                                     (= (FStar.List.Tot.Base.hd uu___829 @x3 @x11) @x15))
                                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                                    (and
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                                     (or
                                      label_4
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                                      (>=
                                       (BoxInt_proj_0 (Prims.op_Addition @x5 (BoxInt 1)))
                                       (BoxInt_proj_0 (BoxInt 0))))
                                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                                     (or
                                      label_5
                                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Pure.Properties.fst(272,67-272,74)
                                      (<
                                       (BoxInt_proj_0 (Prims.op_Addition @x5 (BoxInt 1)))
                                       (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___829 @x3 @x4))))))
                                   :qid @query.9)))
                                :qid @query.8))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Properties.lemma_split3_r_hd, 2)
; STATUS: unsat
