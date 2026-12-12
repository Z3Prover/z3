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
(declare-fun FStar.Tactics.CanonCommSwaps.swap (Term) Term)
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
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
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
(declare-fun Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; Equation for FStar.Tactics.CanonCommSwaps.swap
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(20,4-20,8); use=FStar.Tactics.CanonCommSwaps.fst(20,4-20,8)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.CanonCommSwaps.swap @x0) (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0))
    :pattern ((FStar.Tactics.CanonCommSwaps.swap @x0))
    :qid equation_FStar.Tactics.CanonCommSwaps.swap))
  :named equation_FStar.Tactics.CanonCommSwaps.swap))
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
; haseq for Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(20,25-20,39); use=FStar.Tactics.CanonCommSwaps.fst(20,25-20,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0))))
    :qid haseqTm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
  :named haseqTm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(20,25-20,39); use=FStar.Tactics.CanonCommSwaps.fst(20,25-20,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x2)))
    :qid refinement_interpretation_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
  :named refinement_interpretation_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(20,25-20,39); use=FStar.Tactics.CanonCommSwaps.fst(20,25-20,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
  :named refinement_kinding_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(20,4-20,8); use=FStar.Tactics.CanonCommSwaps.fst(20,4-20,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (FStar.Tactics.CanonCommSwaps.swap @x0) (Tm_type U_zero)))
    :pattern ((FStar.Tactics.CanonCommSwaps.swap @x0))
    :qid typing_FStar.Tactics.CanonCommSwaps.swap))
  :named typing_FStar.Tactics.CanonCommSwaps.swap))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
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
(declare-fun uu___450 () Universe)
; a : Type (Type)
(declare-fun x_9f35a5e3af92cefeba6748191d20d29c_1 () Term)
; binder_x_9f35a5e3af92cefeba6748191d20d29c_1
;;; Fact-ids: 
(assert
 (! (HasType x_9f35a5e3af92cefeba6748191d20d29c_1 (Tm_type uu___450))
  :named binder_x_9f35a5e3af92cefeba6748191d20d29c_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; xs : Prims.list a (Prims.list a)
(declare-fun x_c7f4148d579b9658864a4f214d548372_3 () Term)
; binder_x_c7f4148d579b9658864a4f214d548372_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_c7f4148d579b9658864a4f214d548372_3
   (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
  :named binder_x_c7f4148d579b9658864a4f214d548372_3))
; s : FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n) (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n))
(declare-fun x_cbf7142cc0d813cb7751ff313f49fdef_4 () Term)
; binder_x_cbf7142cc0d813cb7751ff313f49fdef_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_cbf7142cc0d813cb7751ff313f49fdef_4
   (FStar.Tactics.CanonCommSwaps.swap
    (Prims.op_Addition
     (FStar.List.Tot.Base.length
      uu___450
      x_9f35a5e3af92cefeba6748191d20d29c_1
      x_c7f4148d579b9658864a4f214d548372_3)
     x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
  :named binder_x_cbf7142cc0d813cb7751ff313f49fdef_4))
(declare-fun Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,54-29,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a))
  :named refinement_kinding_Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,54-29,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length @u2 @x3 @x4) @x5)))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_9f35a5e3af92cefeba6748191d20d29c_1)
        @x4
        x_c7f4148d579b9658864a4f214d548372_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a))
  :named refinement_interpretation_Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a))
; haseq for Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,54-29,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length @u0 @x1 @x2) @x3)))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b8ad345bb2e18ef07b7a86dd58f6402a))
  :named haseqTm_refine_b8ad345bb2e18ef07b7a86dd58f6402a))
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swap_aux (Universe Term Term Term Term) Term)

(declare-fun Tm_refine_5f85e17865da6c78ccc5a18b7997defd (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17); use=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
  :named refinement_kinding_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17); use=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60)
      (= (FStar.List.Tot.Base.length @u2 @x3 @x1) (FStar.List.Tot.Base.length @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
  :named refinement_interpretation_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
; haseq for Tm_refine_5f85e17865da6c78ccc5a18b7997defd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17); use=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2))))
    :qid haseqTm_refine_5f85e17865da6c78ccc5a18b7997defd))
  :named haseqTm_refine_5f85e17865da6c78ccc5a18b7997defd))
; n: nat -> xs: list a -> s: swap (length xs + n) {xs << xs} -> Pure (list a)
(declare-fun Tm_arrow_2e7e9815006de3e44335e6136f9494ea (Universe) Term)
; kinding_Tm_arrow_2e7e9815006de3e44335e6136f9494ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_2e7e9815006de3e44335e6136f9494ea))
  :named kinding_Tm_arrow_2e7e9815006de3e44335e6136f9494ea))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u2)))
    :qid FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_2e7e9815006de3e44335e6136f9494ea))
  :named FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_2e7e9815006de3e44335e6136f9494ea))
; interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u1))
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.nat)
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType @x5 (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u1 @x2 @x4 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u1 @x2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea.2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea.3))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,27-29,68)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat) (HasType @x4 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u1)))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_2e7e9815006de3e44335e6136f9494ea))
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0) @x1) @x2)
         @x3)
        @x4)
       (FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0) @x1) @x2)
          @x3)
         @x4))
      :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux.1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0)
     (Tm_arrow_2e7e9815006de3e44335e6136f9494ea @u0))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType @x4 (Tm_refine_b8ad345bb2e18ef07b7a86dd58f6402a @u0 @x1 @x3 @x2)))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x3)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
  :named typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (p: Prims.pure_post (Prims.list a)).
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (Prims.list a)).
;         (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match xs with
;                 | [] -> xs
;                 | [_] -> xs
;                 | x1 :: x2 :: xs' ->
;                   (match n = s with
;                     | true -> x2 :: x1 :: xs'
;                     | _ -> x1 :: FStar.Tactics.CanonCommSwaps.apply_swap_aux (n + 1) (x2 :: xs') s)
;                   <:
;                   Prims.list a) ==>
;               (forall (return_val: Prims.list a). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (~(Nil? xs) /\ ~(Cons? xs && Nil? xs.tl) /\ ~(Cons? xs && Cons? xs.tl) ==> Prims.l_False) /\
;         (xs == [] ==> (forall (any_result: Prims.list a). k any_result)) /\
;         (~(Nil? xs) ==>
;           (forall (b: a). xs == [b] ==> (forall (any_result: Prims.list a). k any_result)) /\
;           (~(Cons? xs && Nil? xs.tl) ==>
;             (forall (b: a) (b: a) (b: Prims.list a).
;                 xs == b :: b :: b ==>
;                 Prims.hasEq Prims.nat /\
;                 (forall (any_result: Type0).
;                     Prims.nat == any_result ==>
;                     (forall (any_result: Prims.bool).
;                         n = s == any_result ==>
;                         (forall (k: Prims.pure_post (Prims.list a)).
;                             (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x ==> k x
;                             ) ==>
;                             (n = s == true ==> (forall (any_result: Prims.list a). k any_result)) /\
;                             (~(n = s = true) ==>
;                               (forall (b: Prims.bool).
;                                   n = s == b ==>
;                                   n + 1 >= 0 /\
;                                   (forall (return_val: Prims.nat).
;                                       return_val == n + 1 ==>
;                                       (s < FStar.List.Tot.Base.length xs + n - 1 ==>
;                                         s < FStar.List.Tot.Base.length (b :: b) + (n + 1) - 1) /\
;                                       b :: b << xs /\
;                                       (forall (any_result:
;                                           FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                                 xs +
;                                               n)).
;                                           s == any_result ==>
;                                           (forall (pure_result: Prims.list a).
;                                               FStar.List.Tot.Base.length pure_result ==
;                                               FStar.List.Tot.Base.length (b :: b) ==>
;                                               FStar.Tactics.CanonCommSwaps.apply_swap_aux (n + 1)
;                                                 (b :: b)
;                                                 s ==
;                                               pure_result ==>
;                                               (forall (any_result: Prims.list a). k any_result))))))
;                         )))))))) /\
; (forall (p: Prims.pure_post (Prims.list a)).
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==> p pure_result) ==>
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;         pure_result ==
;         (match xs with
;           | [] -> xs
;           | [_] -> xs
;           | x1 :: x2 :: xs' ->
;             (match n = s with
;               | true -> x2 :: x1 :: xs'
;               | _ -> x1 :: FStar.Tactics.CanonCommSwaps.apply_swap_aux (n + 1) (x2 :: xs') s)
;             <:
;             Prims.list a) ==>
;         (forall (return_val: Prims.list a). return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec apply_swap_aux’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post uu___450 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_1 (HasType @x1 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1)))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (or
             label_2
             ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (=
              (FStar.List.Tot.Base.length uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1 @x1)
              (FStar.List.Tot.Base.length
               uu___450
               x_9f35a5e3af92cefeba6748191d20d29c_1
               x_c7f4148d579b9658864a4f214d548372_3))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (ApplyTT @x0 @x1)))
          :qid @query.1)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.pure_post uu___450 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1)))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
           (forall ((@x2 Term))
            (! (implies
              (implies
               ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
               (=
                @x2
                (let ((@lb3 x_c7f4148d579b9658864a4f214d548372_3))
                 (ite
                  (is-Prims.Nil @lb3)
                  x_c7f4148d579b9658864a4f214d548372_3
                  (ite
                   (and (is-Prims.Cons @lb3) (is-Prims.Nil (Prims.Cons_@tl @lb3)))
                   x_c7f4148d579b9658864a4f214d548372_3
                   (ite
                    (and (is-Prims.Cons @lb3) (is-Prims.Cons (Prims.Cons_@tl @lb3)))
                    (let
                      ((@lb4
                        (Prims.op_Equality
                         Prims.nat
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                         x_cbf7142cc0d813cb7751ff313f49fdef_4)))
                     (ite
                      (= @lb4 (BoxBool true))
                      (Prims.Cons
                       uu___450
                       x_9f35a5e3af92cefeba6748191d20d29c_1
                       (Prims.Cons_@hd (Prims.Cons_@tl @lb3))
                       (Prims.Cons
                        uu___450
                        x_9f35a5e3af92cefeba6748191d20d29c_1
                        (Prims.Cons_@hd @lb3)
                        (Prims.Cons_@tl (Prims.Cons_@tl @lb3))))
                      (Prims.Cons
                       uu___450
                       x_9f35a5e3af92cefeba6748191d20d29c_1
                       (Prims.Cons_@hd @lb3)
                       (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                        uu___450
                        x_9f35a5e3af92cefeba6748191d20d29c_1
                        (Prims.op_Addition x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                        (Prims.Cons
                         uu___450
                         x_9f35a5e3af92cefeba6748191d20d29c_1
                         (Prims.Cons_@hd (Prims.Cons_@tl @lb3))
                         (Prims.Cons_@tl (Prims.Cons_@tl @lb3)))
                        x_cbf7142cc0d813cb7751ff313f49fdef_4))))
                    Tm_unit)))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x3 @x2))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x0 @x3)))
                 :qid @query.4)))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-22,44); use=FStar.Tactics.CanonCommSwaps.fst(25,8-25,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-22,44); use=FStar.Tactics.CanonCommSwaps.fst(25,8-25,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___450
                x_9f35a5e3af92cefeba6748191d20d29c_1
                x_c7f4148d579b9658864a4f214d548372_3)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___450
                 x_9f35a5e3af92cefeba6748191d20d29c_1
                 x_c7f4148d579b9658864a4f214d548372_3))
               (BoxBool_proj_0
                (Prims.uu___is_Nil
                 uu___450
                 x_9f35a5e3af92cefeba6748191d20d29c_1
                 (Prims.__proj__Cons__item__tl
                  uu___450
                  x_9f35a5e3af92cefeba6748191d20d29c_1
                  x_c7f4148d579b9658864a4f214d548372_3)))))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___450
                 x_9f35a5e3af92cefeba6748191d20d29c_1
                 x_c7f4148d579b9658864a4f214d548372_3))
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___450
                 x_9f35a5e3af92cefeba6748191d20d29c_1
                 (Prims.__proj__Cons__item__tl
                  uu___450
                  x_9f35a5e3af92cefeba6748191d20d29c_1
                  x_c7f4148d579b9658864a4f214d548372_3))))))
            label_3)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-26,6); use=FStar.Tactics.CanonCommSwaps.fst(25,8-26,6)
            (=
             x_c7f4148d579b9658864a4f214d548372_3
             (Prims.Nil uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                (ApplyTT @x1 @x2)))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-22,44); use=FStar.Tactics.CanonCommSwaps.fst(25,8-25,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___450
               x_9f35a5e3af92cefeba6748191d20d29c_1
               x_c7f4148d579b9658864a4f214d548372_3)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (and
             ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 x_9f35a5e3af92cefeba6748191d20d29c_1)
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-26,12); use=FStar.Tactics.CanonCommSwaps.fst(25,8-26,12)
                 (=
                  x_c7f4148d579b9658864a4f214d548372_3
                  (Prims.Cons
                   uu___450
                   x_9f35a5e3af92cefeba6748191d20d29c_1
                   @x2
                   (Prims.Nil uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                    (ApplyTT @x1 @x3)))
                  :qid @query.7)))
               :qid @query.6))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
              (not
               ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
               (and
                (BoxBool_proj_0
                 (Prims.uu___is_Cons
                  uu___450
                  x_9f35a5e3af92cefeba6748191d20d29c_1
                  x_c7f4148d579b9658864a4f214d548372_3))
                (BoxBool_proj_0
                 (Prims.uu___is_Nil
                  uu___450
                  x_9f35a5e3af92cefeba6748191d20d29c_1
                  (Prims.__proj__Cons__item__tl
                   uu___450
                   x_9f35a5e3af92cefeba6748191d20d29c_1
                   x_c7f4148d579b9658864a4f214d548372_3)))))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
              (forall ((@x2 Term))
               (! (implies
                 (HasType @x2 x_9f35a5e3af92cefeba6748191d20d29c_1)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                 (forall ((@x3 Term))
                  (! (implies
                    (HasType @x3 x_9f35a5e3af92cefeba6748191d20d29c_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(22,42-27,19); use=FStar.Tactics.CanonCommSwaps.fst(25,8-27,19)
                        (=
                         x_c7f4148d579b9658864a4f214d548372_3
                         (Prims.Cons
                          uu___450
                          x_9f35a5e3af92cefeba6748191d20d29c_1
                          @x2
                          (Prims.Cons uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1 @x3 @x4))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                       (and
                        ;; def=Prims.fst(90,23-90,30); use=FStar.Tactics.CanonCommSwaps.fst(27,26-27,27)
                        (or
                         label_4
                         ;; def=Prims.fst(90,23-90,30); use=FStar.Tactics.CanonCommSwaps.fst(27,26-27,27)
                         (Valid
                          ;; def=Prims.fst(90,23-90,30); use=FStar.Tactics.CanonCommSwaps.fst(27,26-27,27)
                          (Prims.hasEq U_zero Prims.nat)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_type U_zero))
                            ;; def=Prims.fst(556,31-556,32); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                            (= Prims.nat @x5))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.bool)
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(27,26-27,40); use=FStar.Tactics.CanonCommSwaps.fst(27,26-27,40)
                               (=
                                (Prims.op_Equality
                                 Prims.nat
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                 x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                @x6))
                              ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.pure_post
                                    uu___450
                                    (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1)))
                                  ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                     (Valid
                                      ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                      (ApplyTT @x1 @x8))
                                     ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                      (ApplyTT @x7 @x8)))
                                    :weight 0
                                    :pattern ((ApplyTT @x7 @x8))
                                    :qid @query.14)))
                                 ;; def=Prims.fst(355,2-355,39); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                 (and
                                  (implies
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(27,26-27,40); use=FStar.Tactics.CanonCommSwaps.fst(27,26-27,40)
                                   (=
                                    (Prims.op_Equality
                                     Prims.nat
                                     x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                     x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                    (BoxBool true))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                   (forall ((@x8 Term))
                                    (! (implies
                                      (HasType
                                       @x8
                                       (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
                                      ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                      (Valid
                                       ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                       (ApplyTT @x7 @x8)))
                                     :qid @query.15)))
                                  (implies
                                   ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                   (not
                                    ;; def=FStar.Tactics.CanonCommSwaps.fst(27,26-27,40); use=FStar.Tactics.CanonCommSwaps.fst(27,26-27,40)
                                    (=
                                     (Prims.op_Equality
                                      Prims.nat
                                      x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                      x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                     (BoxBool true)))
                                   ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                   (forall ((@x8 Term))
                                    (! (implies
                                      (and
                                       (HasType @x8 Prims.bool)
                                       ;; def=FStar.Tactics.CanonCommSwaps.fst(27,26-29,68); use=FStar.Tactics.CanonCommSwaps.fst(27,26-29,68)
                                       (=
                                        (Prims.op_Equality
                                         Prims.nat
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                         x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                        @x8))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                      (and
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(29,49-29,54)
                                       (or
                                        label_5
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(29,49-29,54)
                                        (>=
                                         (BoxInt_proj_0
                                          (Prims.op_Addition
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                           (BoxInt 1)))
                                         (BoxInt_proj_0 (BoxInt 0))))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                       (forall ((@x9 Term))
                                        (! (implies
                                          (and
                                           (HasType @x9 Prims.nat)
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                           (=
                                            @x9
                                            (Prims.op_Addition
                                             x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                             (BoxInt 1))))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                          (and
                                           (implies
                                            ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(29,67-29,68)
                                            (<
                                             (BoxInt_proj_0 x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                             (BoxInt_proj_0
                                              (Prims.op_Subtraction
                                               (Prims.op_Addition
                                                (FStar.List.Tot.Base.length
                                                 uu___450
                                                 x_9f35a5e3af92cefeba6748191d20d29c_1
                                                 x_c7f4148d579b9658864a4f214d548372_3)
                                                x_bb4e1c9af0265270f8e7a5f250f730e2_2)
                                               (BoxInt 1))))
                                            ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(29,67-29,68)
                                            (or
                                             label_6
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(29,67-29,68)
                                             (<
                                              (BoxInt_proj_0 x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                              (BoxInt_proj_0
                                               (Prims.op_Subtraction
                                                (Prims.op_Addition
                                                 (FStar.List.Tot.Base.length
                                                  uu___450
                                                  x_9f35a5e3af92cefeba6748191d20d29c_1
                                                  (Prims.Cons
                                                   uu___450
                                                   x_9f35a5e3af92cefeba6748191d20d29c_1
                                                   @x3
                                                   @x4))
                                                 (Prims.op_Addition
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                                  (BoxInt 1)))
                                                (BoxInt 1))))))
                                           ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(29,67-29,68)
                                           (or
                                            label_7
                                            ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(29,67-29,68)
                                            (Valid
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(29,67-29,68)
                                             (Prims.precedes
                                              uu___450
                                              uu___450
                                              (Prims.list
                                               uu___450
                                               x_9f35a5e3af92cefeba6748191d20d29c_1)
                                              (Prims.list
                                               uu___450
                                               x_9f35a5e3af92cefeba6748191d20d29c_1)
                                              (Prims.Cons
                                               uu___450
                                               x_9f35a5e3af92cefeba6748191d20d29c_1
                                               @x3
                                               @x4)
                                              x_c7f4148d579b9658864a4f214d548372_3)))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                           (forall ((@x10 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x10
                                                (FStar.Tactics.CanonCommSwaps.swap
                                                 (Prims.op_Addition
                                                  (FStar.List.Tot.Base.length
                                                   uu___450
                                                   x_9f35a5e3af92cefeba6748191d20d29c_1
                                                   x_c7f4148d579b9658864a4f214d548372_3)
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2)))
                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-22,55); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                               (= x_cbf7142cc0d813cb7751ff313f49fdef_4 @x10))
                                              ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(29,34-29,48)
                                              (forall ((@x11 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x11
                                                   (Prims.list
                                                    uu___450
                                                    x_9f35a5e3af92cefeba6748191d20d29c_1))
                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(29,34-29,48)
                                                  (=
                                                   (FStar.List.Tot.Base.length
                                                    uu___450
                                                    x_9f35a5e3af92cefeba6748191d20d29c_1
                                                    @x11)
                                                   (FStar.List.Tot.Base.length
                                                    uu___450
                                                    x_9f35a5e3af92cefeba6748191d20d29c_1
                                                    (Prims.Cons
                                                     uu___450
                                                     x_9f35a5e3af92cefeba6748191d20d29c_1
                                                     @x3
                                                     @x4)))
                                                  ;; def=Prims.fst(578,20-578,22); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                                  (=
                                                   (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                                                    uu___450
                                                    x_9f35a5e3af92cefeba6748191d20d29c_1
                                                    (Prims.op_Addition
                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                                     (BoxInt 1))
                                                    (Prims.Cons
                                                     uu___450
                                                     x_9f35a5e3af92cefeba6748191d20d29c_1
                                                     @x3
                                                     @x4)
                                                    x_cbf7142cc0d813cb7751ff313f49fdef_4)
                                                   @x11))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                                 (forall ((@x12 Term))
                                                  (! (implies
                                                    (HasType
                                                     @x12
                                                     (Prims.list
                                                      uu___450
                                                      x_9f35a5e3af92cefeba6748191d20d29c_1))
                                                    ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                                    (Valid
                                                     ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
                                                     (ApplyTT @x7 @x12)))
                                                   :qid @query.20)))
                                                :qid @query.19)))
                                             :qid @query.18))))
                                         :qid @query.17))))
                                     :qid @query.16)))))
                                :qid @query.13)))
                             :qid @query.12)))
                          :qid @query.11))))
                      :qid @query.10)))
                   :qid @query.9)))
                :qid @query.8)))))))
         :qid @query.2)))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post uu___450 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_8 (HasType @x1 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1)))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (or
             label_9
             ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (=
              (FStar.List.Tot.Base.length uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1 @x1)
              (FStar.List.Tot.Base.length
               uu___450
               x_9f35a5e3af92cefeba6748191d20d29c_1
               x_c7f4148d579b9658864a4f214d548372_3))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
             (ApplyTT @x0 @x1)))
          :qid @query.22)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
           (=
            (FStar.List.Tot.Base.length uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1 @x1)
            (FStar.List.Tot.Base.length
             uu___450
             x_9f35a5e3af92cefeba6748191d20d29c_1
             x_c7f4148d579b9658864a4f214d548372_3))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-29,68); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
           (=
            @x1
            (let ((@lb2 x_c7f4148d579b9658864a4f214d548372_3))
             (ite
              (is-Prims.Nil @lb2)
              x_c7f4148d579b9658864a4f214d548372_3
              (ite
               (and (is-Prims.Cons @lb2) (is-Prims.Nil (Prims.Cons_@tl @lb2)))
               x_c7f4148d579b9658864a4f214d548372_3
               (ite
                (and (is-Prims.Cons @lb2) (is-Prims.Cons (Prims.Cons_@tl @lb2)))
                (let
                  ((@lb3
                    (Prims.op_Equality
                     Prims.nat
                     x_bb4e1c9af0265270f8e7a5f250f730e2_2
                     x_cbf7142cc0d813cb7751ff313f49fdef_4)))
                 (ite
                  (= @lb3 (BoxBool true))
                  (Prims.Cons
                   uu___450
                   x_9f35a5e3af92cefeba6748191d20d29c_1
                   (Prims.Cons_@hd (Prims.Cons_@tl @lb2))
                   (Prims.Cons
                    uu___450
                    x_9f35a5e3af92cefeba6748191d20d29c_1
                    (Prims.Cons_@hd @lb2)
                    (Prims.Cons_@tl (Prims.Cons_@tl @lb2))))
                  (Prims.Cons
                   uu___450
                   x_9f35a5e3af92cefeba6748191d20d29c_1
                   (Prims.Cons_@hd @lb2)
                   (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                    uu___450
                    x_9f35a5e3af92cefeba6748191d20d29c_1
                    (Prims.op_Addition x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                    (Prims.Cons
                     uu___450
                     x_9f35a5e3af92cefeba6748191d20d29c_1
                     (Prims.Cons_@hd (Prims.Cons_@tl @lb2))
                     (Prims.Cons_@tl (Prims.Cons_@tl @lb2)))
                    x_cbf7142cc0d813cb7751ff313f49fdef_4))))
                Tm_unit))))))
          ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.list uu___450 x_9f35a5e3af92cefeba6748191d20d29c_1))
              ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
              (= @x2 @x1))
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
              (ApplyTT @x0 @x2)))
            :qid @query.24)))
         :qid @query.23)))
      :qid @query.21))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.apply_swap_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___450 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (a: Type) (n: Prims.nat) (xs: Prims.list a).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *)
;     FStar.List.Tot.Base.length xs + n >= 0) /\
; (forall (a: Type)
;     (n: Prims.nat)
;     (xs: Prims.list a)
;     (s: FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n))
;     (a: Type)
;     (n: Prims.nat)
;     (xs: Prims.list a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     FStar.List.Tot.Base.length xs + n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec apply_swap_aux’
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
   ;; def=FStar.Tactics.CanonCommSwaps.fst(22,0-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,0-29,68)
   (and
    ;; def=FStar.Tactics.CanonCommSwaps.fst(22,0-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,0-29,68)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___450))
        (HasType @x1 Prims.nat)
        (HasType @x2 (Prims.list uu___450 @x0)))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(22,61-22,76)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(25,2-29,68)
        (>=
         (BoxInt_proj_0 (Prims.op_Addition (FStar.List.Tot.Base.length uu___450 @x0 @x2) @x1))
         (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(22,0-29,68); use=FStar.Tactics.CanonCommSwaps.fst(22,0-29,68)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___450))
        (HasType @x1 Prims.nat)
        (HasType @x2 (Prims.list uu___450 @x0))
        (HasType
         @x3
         (FStar.Tactics.CanonCommSwaps.swap
          (Prims.op_Addition (FStar.List.Tot.Base.length uu___450 @x0 @x2) @x1)))
        (HasType @x4 (Tm_type uu___450))
        (HasType @x5 Prims.nat)
        (HasType @x6 (Prims.list uu___450 @x4)))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(22,61-22,76)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(22,61-22,76)
        (>=
         (BoxInt_proj_0 (Prims.op_Addition (FStar.List.Tot.Base.length uu___450 @x4 @x6) @x5))
         (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.apply_swap_aux, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swap (Universe Term) Term)
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swap@tok (Universe) Term)
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swap_aux (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented
 (Fuel Universe Term Term Term Term)
 Term)
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok (Universe) Term)
; xs: list a -> s: swap (length xs + 0) -> Pure (list a)
(declare-fun Tm_arrow_960e75ec4608ec5fdf96204769c974dd (Universe Term) Term)
; xs: list a -> s: swap (length xs + 0) -> Pure (list a)
(declare-fun Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f (Universe) Term)
; n: nat -> xs: list a -> s: swap (length xs + n) -> Pure (list a)
(declare-fun Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206 (Universe) Term)
(declare-fun Tm_refine_5f85e17865da6c78ccc5a18b7997defd (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4)
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern
     ((FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_dec7f736eea84469923c1933ae0c9018))
  :named @kick_partial_app_dec7f736eea84469923c1933ae0c9018))
; interpretation_Tm_arrow_960e75ec4608ec5fdf96204769c974dd
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-23,17); use=FStar.Tactics.CanonCommSwaps.fst(31,27-31,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_960e75ec4608ec5fdf96204769c974dd @u1 @x2))
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-23,17); use=FStar.Tactics.CanonCommSwaps.fst(31,27-31,41)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType
           @x4
           (FStar.Tactics.CanonCommSwaps.swap
            (Prims.op_Addition (FStar.List.Tot.Base.length @u1 @x2 @x3) (BoxInt 0)))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_960e75ec4608ec5fdf96204769c974dd.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-23,17); use=FStar.Tactics.CanonCommSwaps.fst(31,27-31,41)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_960e75ec4608ec5fdf96204769c974dd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_960e75ec4608ec5fdf96204769c974dd @u1 @x2)))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_960e75ec4608ec5fdf96204769c974dd))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_960e75ec4608ec5fdf96204769c974dd))
; interpretation_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-31,23); use=FStar.Tactics.CanonCommSwaps.fst(31,19-31,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f @u1))
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-31,23); use=FStar.Tactics.CanonCommSwaps.fst(31,19-31,41)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_960e75ec4608ec5fdf96204769c974dd @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f @u1)))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f))
; interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17); use=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206 @u1))
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17); use=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.nat)
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType
           @x5
           (FStar.Tactics.CanonCommSwaps.swap
            (Prims.op_Addition (FStar.List.Tot.Base.length @u1 @x2 @x4) @x3))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u1 @x2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17); use=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206.2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17); use=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206.3))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17); use=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat) (HasType @x4 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206 @u1)))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206))
; Equation for FStar.Tactics.CanonCommSwaps.apply_swap
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14); use=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
     (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0) @x1) (BoxInt 0)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid equation_FStar.Tactics.CanonCommSwaps.apply_swap))
  :named equation_FStar.Tactics.CanonCommSwaps.apply_swap))
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonCommSwaps.apply_swap_aux
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Prims.list @u1 @x2))
      (HasType
       @x5
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length @u1 @x2 @x4) @x3))))
     (=
      (FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 @x4))
       (ite
        (is-Prims.Nil @lb6)
        @x4
        (ite
         (and (is-Prims.Cons @lb6) (is-Prims.Nil (Prims.Cons_@tl @lb6)))
         @x4
         (ite
          (and (is-Prims.Cons @lb6) (is-Prims.Cons (Prims.Cons_@tl @lb6)))
          (let ((@lb7 (Prims.op_Equality Prims.nat @x3 @x5)))
           (ite
            (= @lb7 (BoxBool true))
            (Prims.Cons
             @u1
             @x2
             (Prims.Cons_@hd (Prims.Cons_@tl @lb6))
             (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb6) (Prims.Cons_@tl (Prims.Cons_@tl @lb6))))
            (Prims.Cons
             @u1
             @x2
             (Prims.Cons_@hd @lb6)
             (FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented
              @u0
              @u1
              @x2
              (Prims.op_Addition @x3 (BoxInt 1))
              (Prims.Cons
               @u1
               @x2
               (Prims.Cons_@hd (Prims.Cons_@tl @lb6))
               (Prims.Cons_@tl (Prims.Cons_@tl @lb6)))
              @x5))))
          Tm_unit))))))
    :weight 0
    :pattern
     ((FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
; function token typing
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14); use=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0)
     (Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f @u0))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swap))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swap))
; function token typing
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0)
     (Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206 @u0))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
; haseq for Tm_refine_5f85e17865da6c78ccc5a18b7997defd
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17); use=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2))))
    :qid haseqTm_refine_5f85e17865da6c78ccc5a18b7997defd))
  :named haseqTm_refine_5f85e17865da6c78ccc5a18b7997defd))
; kinding_Tm_arrow_960e75ec4608ec5fdf96204769c974dd
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-23,17); use=FStar.Tactics.CanonCommSwaps.fst(31,27-31,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_960e75ec4608ec5fdf96204769c974dd @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_960e75ec4608ec5fdf96204769c974dd @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_960e75ec4608ec5fdf96204769c974dd))
  :named kinding_Tm_arrow_960e75ec4608ec5fdf96204769c974dd))
; kinding_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,45-31,23); use=FStar.Tactics.CanonCommSwaps.fst(31,19-31,41)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f))
  :named kinding_Tm_arrow_bdd82c4e36c3aa68e98fcec51a01245f))
; kinding_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17); use=FStar.Tactics.CanonCommSwaps.fst(22,27-23,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206))
  :named kinding_Tm_arrow_bfe4e2c78ded79ac8c7f73fc07d44206))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17); use=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60)
      (= (FStar.List.Tot.Base.length @u2 @x3 @x1) (FStar.List.Tot.Base.length @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
  :named refinement_interpretation_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17); use=FStar.Tactics.CanonCommSwaps.fst(23,9-23,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
  :named refinement_kinding_Tm_refine_5f85e17865da6c78ccc5a18b7997defd))
; Name-token correspondence
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14); use=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14); use=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1)
       (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
      :pattern ((ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1))
      :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
      :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap.1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap))
; Name-token correspondence
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0) @x1) @x2)
         @x3)
        @x4)
       (FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0) @x1) @x2)
          @x3)
         @x4))
      :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux.1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Prims.list @u1 @x2))
      (HasType
       @x5
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length @u1 @x2 @x4) @x3))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u1 @x2 @x4)))
    :pattern
     ((FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swap_aux.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14); use=FStar.Tactics.CanonCommSwaps.fst(31,4-31,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
      (Tm_arrow_960e75ec4608ec5fdf96204769c974dd @u0 @x1)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid typing_FStar.Tactics.CanonCommSwaps.apply_swap))
  :named typing_FStar.Tactics.CanonCommSwaps.apply_swap))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swap_aux; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22); use=FStar.Tactics.CanonCommSwaps.fst(22,8-22,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType
       @x4
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length @u0 @x1 @x3) @x2))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x3)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap_aux @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
  :named typing_FStar.Tactics.CanonCommSwaps.apply_swap_aux))
(push) ;; push{1
; universe local constant
(declare-fun uu___319 () Universe)
; a : Type (Type)
(declare-fun x_8fe11045cad05e4db61334196a77eeea_1 () Term)
; binder_x_8fe11045cad05e4db61334196a77eeea_1
;;; Fact-ids: 
(assert
 (! (HasType x_8fe11045cad05e4db61334196a77eeea_1 (Tm_type uu___319))
  :named binder_x_8fe11045cad05e4db61334196a77eeea_1))
; xs : Prims.list a (Prims.list a)
(declare-fun x_76cd96c4660af0db9f958bc2689f02d3_2 () Term)
; binder_x_76cd96c4660af0db9f958bc2689f02d3_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_76cd96c4660af0db9f958bc2689f02d3_2
   (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
  :named binder_x_76cd96c4660af0db9f958bc2689f02d3_2))
; ss : Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)) (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
(declare-fun x_f02746f7f1c8afc03027f9d5f98dc606_3 () Term)
; binder_x_f02746f7f1c8afc03027f9d5f98dc606_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f02746f7f1c8afc03027f9d5f98dc606_3
   (Prims.list
    U_zero
    (FStar.Tactics.CanonCommSwaps.swap
     (FStar.List.Tot.Base.length
      uu___319
      x_8fe11045cad05e4db61334196a77eeea_1
      x_76cd96c4660af0db9f958bc2689f02d3_2))))
  :named binder_x_f02746f7f1c8afc03027f9d5f98dc606_3))
(declare-fun Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,43-38,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8aa419643f3ca0cfae72d57c47a929e1))
  :named refinement_kinding_Tm_refine_8aa419643f3ca0cfae72d57c47a929e1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,43-38,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length @u2 @x3 @x4))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length @u2 @x3 @x4)))
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap
          (FStar.List.Tot.Base.length
           @u2
           x_8fe11045cad05e4db61334196a77eeea_1
           x_76cd96c4660af0db9f958bc2689f02d3_2)))
        @x1
        x_f02746f7f1c8afc03027f9d5f98dc606_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8aa419643f3ca0cfae72d57c47a929e1))
  :named refinement_interpretation_Tm_refine_8aa419643f3ca0cfae72d57c47a929e1))
; haseq for Tm_refine_8aa419643f3ca0cfae72d57c47a929e1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,43-38,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length @u0 @x1 @x2))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u0 @x1 @x2))))
    :qid haseqTm_refine_8aa419643f3ca0cfae72d57c47a929e1))
  :named haseqTm_refine_8aa419643f3ca0cfae72d57c47a929e1))
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swaps (Universe Term Term Term) Term)


; xs: list a -> ss: list (swap (length xs)) {ss << ss} -> Pure (list a)
(declare-fun Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c (Universe) Term)
; kinding_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c))
  :named kinding_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u2)))
    :qid FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c))
  :named FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c))
; interpretation_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u1))
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c.2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47); use=FStar.Tactics.CanonCommSwaps.fst(33,24-38,47)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u1)))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c))
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swaps@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swaps@tok @u0) @x1) @x2) @x3)
       (FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swaps@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps.1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonCommSwaps.apply_swaps@tok @u0)
     (Tm_arrow_eb55a8381aa99c0804068cd8b1a31e7c @u0))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swaps))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.apply_swaps))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_8aa419643f3ca0cfae72d57c47a929e1 @u0 @x1 @x2)))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3)
      (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonCommSwaps.apply_swaps))
  :named typing_FStar.Tactics.CanonCommSwaps.apply_swaps))
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
     (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid @kick_partial_app_f5a550610087628b4119f0f40cd3d8cd))
  :named @kick_partial_app_f5a550610087628b4119f0f40cd3d8cd))





; Encoding query formula : (forall (p: Prims.pure_post (Prims.list a)).
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (Prims.list a)).
;         (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match ss with
;                 | [] -> xs
;                 | s :: ss' ->
;                   FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swap xs
;                         s)
;                     ss') ==>
;               (forall (return_val: Prims.list a). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (~(Nil? ss) /\ ~(Cons? ss) ==> Prims.l_False) /\
;         (ss == [] ==> (forall (any_result: Prims.list a). k any_result)) /\
;         (~(Nil? ss) ==>
;           (forall (b: FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;               (b: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;               ss == b :: b ==>
;               (b < FStar.List.Tot.Base.length xs - 1 ==> b < FStar.List.Tot.Base.length xs + 0 - 1) /\
;               (forall (any_result:
;                   FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)).
;                   b == any_result ==>
;                   (forall (pure_result: Prims.list a).
;                       FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;                       FStar.Tactics.CanonCommSwaps.apply_swap xs b == pure_result ==>
;                       (forall (x: Prims.nat).
;                           x < FStar.List.Tot.Base.length xs - 1 <==>
;                           x <
;                           FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swap xs b) -
;                           1) /\ b << ss /\
;                       (forall (any_result:
;                           Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs
;                                   ))).
;                           b == any_result ==>
;                           (forall (pure_result: Prims.list a).
;                               FStar.List.Tot.Base.length pure_result ==
;                               FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swap xs
;                                     b) ==>
;                               k pure_result)))))))) /\
; (forall (p: Prims.pure_post (Prims.list a)).
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==> p pure_result) ==>
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;         pure_result ==
;         (match ss with
;           | [] -> xs
;           | s :: ss' ->
;             FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swap xs s)
;               ss') ==>
;         (forall (return_val: Prims.list a). return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec apply_swaps’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post uu___319 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_1 (HasType @x1 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1)))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (or
             label_2
             ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
             (=
              (FStar.List.Tot.Base.length uu___319 x_8fe11045cad05e4db61334196a77eeea_1 @x1)
              (FStar.List.Tot.Base.length
               uu___319
               x_8fe11045cad05e4db61334196a77eeea_1
               x_76cd96c4660af0db9f958bc2689f02d3_2))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
             (ApplyTT @x0 @x1)))
          :qid @query.1)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.pure_post uu___319 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1)))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
           (forall ((@x2 Term))
            (! (implies
              (implies
               ;; def=FStar.Tactics.CanonCommSwaps.fst(34,9-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
               (=
                @x2
                (let ((@lb3 x_f02746f7f1c8afc03027f9d5f98dc606_3))
                 (ite
                  (is-Prims.Nil @lb3)
                  x_76cd96c4660af0db9f958bc2689f02d3_2
                  (ite
                   (is-Prims.Cons @lb3)
                   (FStar.Tactics.CanonCommSwaps.apply_swaps
                    uu___319
                    x_8fe11045cad05e4db61334196a77eeea_1
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Tactics.CanonCommSwaps.apply_swap@tok uu___319)
                       x_8fe11045cad05e4db61334196a77eeea_1)
                      x_76cd96c4660af0db9f958bc2689f02d3_2)
                     (Prims.Cons_@hd @lb3))
                    (Prims.Cons_@tl @lb3))
                   Tm_unit))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x3 @x2))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x0 @x3)))
                 :qid @query.4)))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-33,45); use=FStar.Tactics.CanonCommSwaps.fst(36,8-36,10)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-33,45); use=FStar.Tactics.CanonCommSwaps.fst(36,8-36,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-33,45); use=FStar.Tactics.CanonCommSwaps.fst(36,8-36,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  uu___319
                  x_8fe11045cad05e4db61334196a77eeea_1
                  x_76cd96c4660af0db9f958bc2689f02d3_2))
                x_f02746f7f1c8afc03027f9d5f98dc606_3)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-33,45); use=FStar.Tactics.CanonCommSwaps.fst(36,8-36,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-33,45); use=FStar.Tactics.CanonCommSwaps.fst(36,8-36,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  uu___319
                  x_8fe11045cad05e4db61334196a77eeea_1
                  x_76cd96c4660af0db9f958bc2689f02d3_2))
                x_f02746f7f1c8afc03027f9d5f98dc606_3))))
            label_3)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-37,6); use=FStar.Tactics.CanonCommSwaps.fst(36,8-37,6)
            (=
             x_f02746f7f1c8afc03027f9d5f98dc606_3
             (Prims.Nil
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                uu___319
                x_8fe11045cad05e4db61334196a77eeea_1
                x_76cd96c4660af0db9f958bc2689f02d3_2))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                (ApplyTT @x1 @x2)))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-33,45); use=FStar.Tactics.CanonCommSwaps.fst(36,8-36,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 uu___319
                 x_8fe11045cad05e4db61334196a77eeea_1
                 x_76cd96c4660af0db9f958bc2689f02d3_2))
               x_f02746f7f1c8afc03027f9d5f98dc606_3)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (forall ((@x2 Term))
             (! (implies
               (HasType
                @x2
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  uu___319
                  x_8fe11045cad05e4db61334196a77eeea_1
                  x_76cd96c4660af0db9f958bc2689f02d3_2)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.list
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       uu___319
                       x_8fe11045cad05e4db61334196a77eeea_1
                       x_76cd96c4660af0db9f958bc2689f02d3_2))))
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-38,10); use=FStar.Tactics.CanonCommSwaps.fst(36,8-38,10)
                   (=
                    x_f02746f7f1c8afc03027f9d5f98dc606_3
                    (Prims.Cons
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       uu___319
                       x_8fe11045cad05e4db61334196a77eeea_1
                       x_76cd96c4660af0db9f958bc2689f02d3_2))
                     @x2
                     @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                  (and
                   (implies
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,41-38,42)
                    (<
                     (BoxInt_proj_0 @x2)
                     (BoxInt_proj_0
                      (Prims.op_Subtraction
                       (FStar.List.Tot.Base.length
                        uu___319
                        x_8fe11045cad05e4db61334196a77eeea_1
                        x_76cd96c4660af0db9f958bc2689f02d3_2)
                       (BoxInt 1))))
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,41-38,42)
                    (or
                     label_4
                     ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,41-38,42)
                     (<
                      (BoxInt_proj_0 @x2)
                      (BoxInt_proj_0
                       (Prims.op_Subtraction
                        (Prims.op_Addition
                         (FStar.List.Tot.Base.length
                          uu___319
                          x_8fe11045cad05e4db61334196a77eeea_1
                          x_76cd96c4660af0db9f958bc2689f02d3_2)
                         (BoxInt 0))
                        (BoxInt 1))))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType
                        @x4
                        (FStar.Tactics.CanonCommSwaps.swap
                         (FStar.List.Tot.Base.length
                          uu___319
                          x_8fe11045cad05e4db61334196a77eeea_1
                          x_76cd96c4660af0db9f958bc2689f02d3_2)))
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-38,5); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                       (= @x2 @x4))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(38,27-38,37)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(38,27-38,37)
                          (=
                           (FStar.List.Tot.Base.length
                            uu___319
                            x_8fe11045cad05e4db61334196a77eeea_1
                            @x5)
                           (FStar.List.Tot.Base.length
                            uu___319
                            x_8fe11045cad05e4db61334196a77eeea_1
                            x_76cd96c4660af0db9f958bc2689f02d3_2))
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(33,31-38,43); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                          (=
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.Tactics.CanonCommSwaps.apply_swap@tok uu___319)
                              x_8fe11045cad05e4db61334196a77eeea_1)
                             x_76cd96c4660af0db9f958bc2689f02d3_2)
                            @x2)
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                         (and
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                          (forall ((@x6 Term))
                           (! (implies
                             (HasType @x6 Prims.nat)
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                             (or
                              label_5
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                              (iff
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                               (<
                                (BoxInt_proj_0 @x6)
                                (BoxInt_proj_0
                                 (Prims.op_Subtraction
                                  (FStar.List.Tot.Base.length
                                   uu___319
                                   x_8fe11045cad05e4db61334196a77eeea_1
                                   x_76cd96c4660af0db9f958bc2689f02d3_2)
                                  (BoxInt 1))))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                               (<
                                (BoxInt_proj_0 @x6)
                                (BoxInt_proj_0
                                 (Prims.op_Subtraction
                                  (FStar.List.Tot.Base.length
                                   uu___319
                                   x_8fe11045cad05e4db61334196a77eeea_1
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Tactics.CanonCommSwaps.apply_swap@tok uu___319)
                                      x_8fe11045cad05e4db61334196a77eeea_1)
                                     x_76cd96c4660af0db9f958bc2689f02d3_2)
                                    @x2))
                                  (BoxInt 1)))))))
                            :qid @query.10))
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                          (or
                           label_6
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                           (Valid
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(38,44-38,47)
                            (Prims.precedes
                             U_zero
                             U_zero
                             (Prims.list
                              U_zero
                              (FStar.Tactics.CanonCommSwaps.swap
                               (FStar.List.Tot.Base.length
                                uu___319
                                x_8fe11045cad05e4db61334196a77eeea_1
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Tactics.CanonCommSwaps.apply_swap@tok uu___319)
                                   x_8fe11045cad05e4db61334196a77eeea_1)
                                  x_76cd96c4660af0db9f958bc2689f02d3_2)
                                 @x2))))
                             (Prims.list
                              U_zero
                              (FStar.Tactics.CanonCommSwaps.swap
                               (FStar.List.Tot.Base.length
                                uu___319
                                x_8fe11045cad05e4db61334196a77eeea_1
                                x_76cd96c4660af0db9f958bc2689f02d3_2)))
                             @x3
                             x_f02746f7f1c8afc03027f9d5f98dc606_3)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (Prims.list
                                U_zero
                                (FStar.Tactics.CanonCommSwaps.swap
                                 (FStar.List.Tot.Base.length
                                  uu___319
                                  x_8fe11045cad05e4db61334196a77eeea_1
                                  x_76cd96c4660af0db9f958bc2689f02d3_2))))
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(33,43-38,10); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
                              (= @x3 @x6))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(38,14-38,25)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(38,14-38,25)
                                 (=
                                  (FStar.List.Tot.Base.length
                                   uu___319
                                   x_8fe11045cad05e4db61334196a77eeea_1
                                   @x7)
                                  (FStar.List.Tot.Base.length
                                   uu___319
                                   x_8fe11045cad05e4db61334196a77eeea_1
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Tactics.CanonCommSwaps.apply_swap@tok uu___319)
                                      x_8fe11045cad05e4db61334196a77eeea_1)
                                     x_76cd96c4660af0db9f958bc2689f02d3_2)
                                    @x2))))
                                ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(38,14-38,25)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(38,14-38,25)
                                 (ApplyTT @x1 @x7)))
                               :qid @query.12)))
                            :qid @query.11))))
                        :qid @query.9)))
                     :qid @query.8))))
                 :qid @query.7)))
              :qid @query.6)))))
         :qid @query.2)))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post uu___319 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_7 (HasType @x1 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1)))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (or
             label_8
             ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
             (=
              (FStar.List.Tot.Base.length uu___319 x_8fe11045cad05e4db61334196a77eeea_1 @x1)
              (FStar.List.Tot.Base.length
               uu___319
               x_8fe11045cad05e4db61334196a77eeea_1
               x_76cd96c4660af0db9f958bc2689f02d3_2))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
             (ApplyTT @x0 @x1)))
          :qid @query.14)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
           (=
            (FStar.List.Tot.Base.length uu___319 x_8fe11045cad05e4db61334196a77eeea_1 @x1)
            (FStar.List.Tot.Base.length
             uu___319
             x_8fe11045cad05e4db61334196a77eeea_1
             x_76cd96c4660af0db9f958bc2689f02d3_2))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(34,9-38,47); use=FStar.Tactics.CanonCommSwaps.fst(36,2-38,47)
           (=
            @x1
            (let ((@lb2 x_f02746f7f1c8afc03027f9d5f98dc606_3))
             (ite
              (is-Prims.Nil @lb2)
              x_76cd96c4660af0db9f958bc2689f02d3_2
              (ite
               (is-Prims.Cons @lb2)
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                uu___319
                x_8fe11045cad05e4db61334196a77eeea_1
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Tactics.CanonCommSwaps.apply_swap@tok uu___319)
                   x_8fe11045cad05e4db61334196a77eeea_1)
                  x_76cd96c4660af0db9f958bc2689f02d3_2)
                 (Prims.Cons_@hd @lb2))
                (Prims.Cons_@tl @lb2))
               Tm_unit)))))
          ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.list uu___319 x_8fe11045cad05e4db61334196a77eeea_1))
              ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
              (= @x2 @x1))
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
              (ApplyTT @x0 @x2)))
            :qid @query.16)))
         :qid @query.15)))
      :qid @query.13))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.apply_swaps, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.count (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.count.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.Tactics.CanonCommSwaps.equal_counts (Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 (Term Term Term) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.count; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.count @x0 @x1 @x2)
     (FStar.List.Tot.Base.count.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.count @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.count.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.count.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.count; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.count.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.count.fuel_instrumented))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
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
; Equation for FStar.Tactics.CanonCommSwaps.equal_counts
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.equal_counts; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(40,4-40,16); use=FStar.Tactics.CanonCommSwaps.fst(40,4-40,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2)
     (Prims.l_Forall U_zero @x0 (Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x0 @x1 @x2)))
    :pattern ((FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2))
    :qid defn_equation_FStar.Tactics.CanonCommSwaps.equal_counts))
  :named defn_equation_FStar.Tactics.CanonCommSwaps.equal_counts))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Tactics.CanonCommSwaps.equal_counts
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.equal_counts; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(40,4-40,16); use=FStar.Tactics.CanonCommSwaps.fst(40,4-40,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2))
     ;; def=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81); use=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.Tactics.CanonCommSwaps.fst(41,56-41,80); use=FStar.Tactics.CanonCommSwaps.fst(41,56-41,80)
        (= (FStar.List.Tot.Base.count @x0 @x3 @x1) (FStar.List.Tot.Base.count @x0 @x3 @x2)))
       :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x3 @x1))
       :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x3 @x2))
       :qid equation_FStar.Tactics.CanonCommSwaps.equal_counts.1)))
    :pattern ((FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2))
    :qid equation_FStar.Tactics.CanonCommSwaps.equal_counts))
  :named equation_FStar.Tactics.CanonCommSwaps.equal_counts))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.count
;;; Fact-ids: Name FStar.List.Tot.Base.count; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.List.Tot.Base.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (Prims.op_Equality @x1 @x2 (Prims.Cons_@hd @lb4))))
          (ite
           (= @lb5 (BoxBool true))
           (Prims.op_Addition
            (BoxInt 1)
            (FStar.List.Tot.Base.count.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4)))
           (FStar.List.Tot.Base.count.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.count.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.count.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.count.fuel_instrumented))
; interpretation_Tm_abs_76094a7e89dc9a07419a69e48ecb3a98
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.equal_counts; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81); use=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      Prims.nat
      (FStar.List.Tot.Base.count @x1 @x0 @x2)
      (FStar.List.Tot.Base.count @x1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_76094a7e89dc9a07419a69e48ecb3a98))
  :named interpretation_Tm_abs_76094a7e89dc9a07419a69e48ecb3a98))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.equal_counts; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81); use=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x0 @x1 @x2)))
     ;; def=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81); use=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.Tactics.CanonCommSwaps.fst(41,56-41,80); use=FStar.Tactics.CanonCommSwaps.fst(41,56-41,80)
        (= (FStar.List.Tot.Base.count @x0 @x3 @x1) (FStar.List.Tot.Base.count @x0 @x3 @x2)))
       :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x3 @x1))
       :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x3 @x2))
       :qid l_quant_interp_13b15929b1418da9668a0bb0a1be7d98.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x0 @x1 @x2))))
    :qid l_quant_interp_13b15929b1418da9668a0bb0a1be7d98))
  :named l_quant_interp_13b15929b1418da9668a0bb0a1be7d98))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.count; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.List.Tot.Base.count.fuel_instrumented @u0 @x1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.count.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.count.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.count.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.count; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.List.Tot.Base.count @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.count @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.count))
  :named typing_FStar.List.Tot.Base.count))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.equal_counts; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(40,4-40,16); use=FStar.Tactics.CanonCommSwaps.fst(40,4-40,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonCommSwaps.equal_counts))
  :named typing_FStar.Tactics.CanonCommSwaps.equal_counts))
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
; typing_Tm_abs_76094a7e89dc9a07419a69e48ecb3a98
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.equal_counts; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81); use=FStar.Tactics.CanonCommSwaps.fst(41,2-41,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_76094a7e89dc9a07419a69e48ecb3a98 @x0 @x1 @x2))
    :qid typing_Tm_abs_76094a7e89dc9a07419a69e48ecb3a98))
  :named typing_Tm_abs_76094a7e89dc9a07419a69e48ecb3a98))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (h: a) (xs: Prims.list a) (ys: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Tactics.CanonCommSwaps.equal_counts xs ys /\
;     (forall (pure_result: Prims.unit).
;         FStar.Tactics.CanonCommSwaps.equal_counts (h :: xs) (h :: ys) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extend_equal_counts’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (Prims.list U_zero @x0))
       (HasType @x3 (Prims.list U_zero @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(44,12-44,30); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(44,12-44,30); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
           (FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x2 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.CanonCommSwaps.fst(45,11-45,39); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
              (or
               label_2
               ;; def=FStar.Tactics.CanonCommSwaps.fst(45,11-45,39); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
               (Valid
                ;; def=FStar.Tactics.CanonCommSwaps.fst(45,11-45,39); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
                (FStar.Tactics.CanonCommSwaps.equal_counts
                 @x0
                 (Prims.Cons U_zero @x0 @x1 @x2)
                 (Prims.Cons U_zero @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(47,2-47,4)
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.extend_equal_counts, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (h: a) (xs: Prims.list a) (ys: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Tactics.CanonCommSwaps.equal_counts (h :: xs) (h :: ys) /\
;     (forall (pure_result: Prims.unit).
;         FStar.Tactics.CanonCommSwaps.equal_counts xs ys ==> p pure_result) ==>
;     (forall (e: a). {:pattern FStar.List.Tot.Base.count e xs\/FStar.List.Tot.Base.count e ys}
;         FStar.List.Tot.Base.count e (h :: xs) == FStar.List.Tot.Base.count e (h :: ys)) /\
;     (forall (pure_result: Prims.unit).
;         (forall (e: a). {:pattern FStar.List.Tot.Base.count e xs\/FStar.List.Tot.Base.count e ys}
;             FStar.List.Tot.Base.count e (h :: xs) == FStar.List.Tot.Base.count e (h :: ys)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let retract_equal_counts’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (Prims.list U_zero @x0))
       (HasType @x3 (Prims.list U_zero @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(50,12-50,40); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(50,12-50,40); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
           (FStar.Tactics.CanonCommSwaps.equal_counts
            @x0
            (Prims.Cons U_zero @x0 @x1 @x2)
            (Prims.Cons U_zero @x0 @x1 @x3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.CanonCommSwaps.fst(51,11-51,29); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
              (or
               label_2
               ;; def=FStar.Tactics.CanonCommSwaps.fst(51,11-51,29); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
               (Valid
                ;; def=FStar.Tactics.CanonCommSwaps.fst(51,11-51,29); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
                (FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
         (and
          ;; def=FStar.Tactics.CanonCommSwaps.fst(53,9-53,98); use=FStar.Tactics.CanonCommSwaps.fst(53,9-53,98)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=FStar.Tactics.CanonCommSwaps.fst(53,63-53,97); use=FStar.Tactics.CanonCommSwaps.fst(53,63-53,97)
             (or
              label_3
              ;; def=FStar.Tactics.CanonCommSwaps.fst(53,63-53,97); use=FStar.Tactics.CanonCommSwaps.fst(53,63-53,97)
              (=
               (FStar.List.Tot.Base.count @x0 @x5 (Prims.Cons U_zero @x0 @x1 @x2))
               (FStar.List.Tot.Base.count @x0 @x5 (Prims.Cons U_zero @x0 @x1 @x3)))))
            :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x5 @x2))
            :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x5 @x3))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.Tactics.CanonCommSwaps.fst(53,9-53,98); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,8)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(53,63-53,97); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,8)
                 (=
                  (FStar.List.Tot.Base.count @x0 @x6 (Prims.Cons U_zero @x0 @x1 @x2))
                  (FStar.List.Tot.Base.count @x0 @x6 (Prims.Cons U_zero @x0 @x1 @x3))))
                :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x6 @x2))
                :pattern ((FStar.List.Tot.Base.count.fuel_instrumented ZFuel @x0 @x6 @x3))
                :qid @query.5)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(53,2-53,98)
              (ApplyTT @x4 @x5)))
            :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.retract_equal_counts, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
(declare-fun FStar.Tactics.CanonCommSwaps.apply_swaps (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented
 (Fuel Universe Term Term Term)
 Term)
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swaps; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3)
     (FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swaps; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern
     ((FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swaps; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
     (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid @kick_partial_app_cbd8538b7c11da816d4809daaa82e837))
  :named @kick_partial_app_cbd8538b7c11da816d4809daaa82e837))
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
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonCommSwaps.apply_swaps
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swaps; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType
       @x4
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length @u1 @x2 @x3)))))
     (=
      (FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        @x3
        (ite
         (is-Prims.Cons @lb5)
         (FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented
          @u0
          @u1
          @x2
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u1) @x2) @x3)
           (Prims.Cons_@hd @lb5))
          (Prims.Cons_@tl @lb5))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swaps; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType
       @x4
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length @u1 @x2 @x3)))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u1 @x2 @x3)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.apply_swaps.fuel_instrumented))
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
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.apply_swaps; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19); use=FStar.Tactics.CanonCommSwaps.fst(33,8-33,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType
       @x3
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length @u0 @x1 @x2)))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3)
      (Tm_refine_5f85e17865da6c78ccc5a18b7997defd @u0 @x1 @x2)))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swaps @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonCommSwaps.apply_swaps))
  :named typing_FStar.Tactics.CanonCommSwaps.apply_swaps))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; ss1 : FStar.Tactics.CanonCommSwaps.swaps_for xs (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
(declare-fun x_22dbaebb48358ceb7fd47e9333077e0c_2 () Term)
; binder_x_22dbaebb48358ceb7fd47e9333077e0c_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_22dbaebb48358ceb7fd47e9333077e0c_2
   (Prims.list
    U_zero
    (FStar.Tactics.CanonCommSwaps.swap
     (FStar.List.Tot.Base.length
      U_zero
      x_9cd1733a5204f989dbb2f01d5984df93_0
      x_b7e5de572d8603e64ece0cd9fa03750b_1))))
  :named binder_x_22dbaebb48358ceb7fd47e9333077e0c_2))
; ss2 : FStar.Tactics.CanonCommSwaps.swaps_for xs (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
(declare-fun x_22dbaebb48358ceb7fd47e9333077e0c_3 () Term)
; binder_x_22dbaebb48358ceb7fd47e9333077e0c_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_22dbaebb48358ceb7fd47e9333077e0c_3
   (Prims.list
    U_zero
    (FStar.Tactics.CanonCommSwaps.swap
     (FStar.List.Tot.Base.length
      U_zero
      x_9cd1733a5204f989dbb2f01d5984df93_0
      x_b7e5de572d8603e64ece0cd9fa03750b_1))))
  :named binder_x_22dbaebb48358ceb7fd47e9333077e0c_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.CanonCommSwaps.append_swaps (Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.CanonCommSwaps.append_swaps@tok () Term)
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
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(58,70-60,17); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
     (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid @kick_partial_app_f452a441d17320dc725555f303d4f27a))
  :named @kick_partial_app_f452a441d17320dc725555f303d4f27a))






; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     forall (pure_result: Prims.list a).
;       FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;       FStar.Tactics.CanonCommSwaps.apply_swaps xs (ss1 @ ss2) == pure_result ==>
;       (forall (pure_result: Prims.list a).
;           FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;           FStar.Tactics.CanonCommSwaps.apply_swaps xs ss1 == pure_result ==>
;           (forall (x: Prims.nat).
;               x < FStar.List.Tot.Base.length xs - 1 <==>
;               x < FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swaps xs ss1) - 1))
; ) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Tactics.CanonCommSwaps.apply_swaps xs (ss1 @ ss2) ==
;         FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swaps xs ss1)
;           ss2 ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? ss1) /\ ~(Cons? ss1) ==> Prims.l_False) /\
;         (ss1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? ss1) ==>
;           (forall (b: FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;               (b: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;               ss1 == b :: b ==>
;               (b < FStar.List.Tot.Base.length xs - 1 ==> b < FStar.List.Tot.Base.length xs + 0 - 1) /\
;               (forall (any_result:
;                   FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)).
;                   b == any_result ==>
;                   (forall (pure_result: Prims.list a).
;                       FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;                       FStar.Tactics.CanonCommSwaps.apply_swap xs b == pure_result ==>
;                       (forall (x: Prims.nat).
;                           x < FStar.List.Tot.Base.length xs - 1 <==>
;                           x <
;                           FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swap xs b) -
;                           1) /\
;                       (forall (any_result:
;                           Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs
;                                   ))).
;                           b == any_result ==>
;                           (forall (x: Prims.nat).
;                               x < FStar.List.Tot.Base.length xs - 1 <==>
;                               x <
;                               FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swap xs
;                                     b) -
;                               1) /\ b << ss1 /\
;                           (forall (any_result:
;                               Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                         xs))).
;                               ss2 == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swap
;                                         xs
;                                         b)
;                                     (b @ ss2) ==
;                                   FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swaps
;                                         (FStar.Tactics.CanonCommSwaps.apply_swap xs b)
;                                         b)
;                                     ss2 ==>
;                                   k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec append_swaps’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
           (=
            (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_1))
           ;; def=Prims.fst(160,41-160,42); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
           (=
            (FStar.Tactics.CanonCommSwaps.apply_swaps
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_1
             (FStar.List.Tot.Base.op_At
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1))
              x_22dbaebb48358ceb7fd47e9333077e0c_2
              x_22dbaebb48358ceb7fd47e9333077e0c_3))
            @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
              ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
              (=
               (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1))
              ;; def=FStar.Tactics.CanonCommSwaps.fst(33,31-59,73); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
              (=
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                x_22dbaebb48358ceb7fd47e9333077e0c_2)
               @x2))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(58,50-58,53); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Prims.nat)
                ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(58,50-58,53)
                (or
                 label_1
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                 (iff
                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                  (<
                   (BoxInt_proj_0 @x3)
                   (BoxInt_proj_0
                    (Prims.op_Subtraction
                     (FStar.List.Tot.Base.length
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_b7e5de572d8603e64ece0cd9fa03750b_1)
                     (BoxInt 1))))
                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                  (<
                   (BoxInt_proj_0 @x3)
                   (BoxInt_proj_0
                    (Prims.op_Subtraction
                     (FStar.List.Tot.Base.length
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (FStar.Tactics.CanonCommSwaps.apply_swaps
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_1
                       x_22dbaebb48358ceb7fd47e9333077e0c_2))
                     (BoxInt 1)))))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
            (or
             label_3
             ;; def=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
             (=
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1
               (FStar.List.Tot.Base.op_At
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                x_22dbaebb48358ceb7fd47e9333077e0c_2
                x_22dbaebb48358ceb7fd47e9333077e0c_3))
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                x_22dbaebb48358ceb7fd47e9333077e0c_2)
               x_22dbaebb48358ceb7fd47e9333077e0c_3))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
             (ApplyTT @x0 @x1)))
          :qid @query.5)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-58,49); use=FStar.Tactics.CanonCommSwaps.fst(62,8-62,11)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-58,49); use=FStar.Tactics.CanonCommSwaps.fst(62,8-62,11)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-58,49); use=FStar.Tactics.CanonCommSwaps.fst(62,8-62,11)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                x_22dbaebb48358ceb7fd47e9333077e0c_2)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-58,49); use=FStar.Tactics.CanonCommSwaps.fst(62,8-62,11)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-58,49); use=FStar.Tactics.CanonCommSwaps.fst(62,8-62,11)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                x_22dbaebb48358ceb7fd47e9333077e0c_2))))
            label_4)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-63,6); use=FStar.Tactics.CanonCommSwaps.fst(62,8-63,6)
            (=
             x_22dbaebb48358ceb7fd47e9333077e0c_2
             (Prims.Nil
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                (ApplyTT @x1 @x2)))
              :qid @query.8)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-58,49); use=FStar.Tactics.CanonCommSwaps.fst(62,8-62,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_1))
               x_22dbaebb48358ceb7fd47e9333077e0c_2)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType
                @x2
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_1)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.list
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-64,8); use=FStar.Tactics.CanonCommSwaps.fst(62,8-64,8)
                   (=
                    x_22dbaebb48358ceb7fd47e9333077e0c_2
                    (Prims.Cons
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_1))
                     @x2
                     @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                  (and
                   (implies
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,40-64,41)
                    (<
                     (BoxInt_proj_0 @x2)
                     (BoxInt_proj_0
                      (Prims.op_Subtraction
                       (FStar.List.Tot.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b7e5de572d8603e64ece0cd9fa03750b_1)
                       (BoxInt 1))))
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,40-64,41)
                    (or
                     label_5
                     ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,40-64,41)
                     (<
                      (BoxInt_proj_0 @x2)
                      (BoxInt_proj_0
                       (Prims.op_Subtraction
                        (Prims.op_Addition
                         (FStar.List.Tot.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_b7e5de572d8603e64ece0cd9fa03750b_1)
                         (BoxInt 0))
                        (BoxInt 1))))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType
                        @x4
                        (FStar.Tactics.CanonCommSwaps.swap
                         (FStar.List.Tot.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-64,5); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                       (= @x2 @x4))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(64,26-64,36)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(64,26-64,36)
                          (=
                           (FStar.List.Tot.Base.length
                            U_zero
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            @x5)
                           (FStar.List.Tot.Base.length
                            U_zero
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_b7e5de572d8603e64ece0cd9fa03750b_1))
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(58,34-64,42); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                          (=
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                              x_9cd1733a5204f989dbb2f01d5984df93_0)
                             x_b7e5de572d8603e64ece0cd9fa03750b_1)
                            @x2)
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                         (and
                          ;; def=FStar.Tactics.CanonCommSwaps.fst(64,43-64,44); use=FStar.Tactics.CanonCommSwaps.fst(64,43-64,44)
                          (forall ((@x6 Term))
                           (! (implies
                             (HasType @x6 Prims.nat)
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,43-64,44)
                             (or
                              label_6
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,43-64,44)
                              (iff
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,43-64,44)
                               (<
                                (BoxInt_proj_0 @x6)
                                (BoxInt_proj_0
                                 (Prims.op_Subtraction
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                  (BoxInt 1))))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,43-64,44)
                               (<
                                (BoxInt_proj_0 @x6)
                                (BoxInt_proj_0
                                 (Prims.op_Subtraction
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                    @x2))
                                  (BoxInt 1)))))))
                            :qid @query.13))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (Prims.list
                                U_zero
                                (FStar.Tactics.CanonCommSwaps.swap
                                 (FStar.List.Tot.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-64,8); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                              (= @x3 @x6))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                             (and
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                              (forall ((@x7 Term))
                               (! (implies
                                 (HasType @x7 Prims.nat)
                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                                 (or
                                  label_7
                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                                  (iff
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                                   (<
                                    (BoxInt_proj_0 @x7)
                                    (BoxInt_proj_0
                                     (Prims.op_Subtraction
                                      (FStar.List.Tot.Base.length
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                      (BoxInt 1))))
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                                   (<
                                    (BoxInt_proj_0 @x7)
                                    (BoxInt_proj_0
                                     (Prims.op_Subtraction
                                      (FStar.List.Tot.Base.length
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                                         x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                        @x2))
                                      (BoxInt 1)))))))
                                :qid @query.15))
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                              (or
                               label_8
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                               (Valid
                                ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(64,45-64,48)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (Prims.list
                                  U_zero
                                  (FStar.Tactics.CanonCommSwaps.swap
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                      x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                     @x2))))
                                 (Prims.list
                                  U_zero
                                  (FStar.Tactics.CanonCommSwaps.swap
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                                 @x3
                                 x_22dbaebb48358ceb7fd47e9333077e0c_2)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.list
                                    U_zero
                                    (FStar.Tactics.CanonCommSwaps.swap
                                     (FStar.List.Tot.Base.length
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(58,50-58,53); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
                                  (= x_22dbaebb48358ceb7fd47e9333077e0c_3 @x7))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(64,12-64,24)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77); use=FStar.Tactics.CanonCommSwaps.fst(64,12-64,24)
                                     (=
                                      (FStar.Tactics.CanonCommSwaps.apply_swaps
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                                         x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                        @x2)
                                       (FStar.List.Tot.Base.op_At
                                        U_zero
                                        (FStar.Tactics.CanonCommSwaps.swap
                                         (FStar.List.Tot.Base.length
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                             x_9cd1733a5204f989dbb2f01d5984df93_0)
                                            x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                           @x2)))
                                        @x3
                                        x_22dbaebb48358ceb7fd47e9333077e0c_3))
                                      (FStar.Tactics.CanonCommSwaps.apply_swaps
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       (FStar.Tactics.CanonCommSwaps.apply_swaps
                                        U_zero
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                           x_9cd1733a5204f989dbb2f01d5984df93_0)
                                          x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                         @x2)
                                        @x3)
                                       x_22dbaebb48358ceb7fd47e9333077e0c_3)))
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(64,12-64,24)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(64,12-64,24)
                                     (ApplyTT @x1 @x8)))
                                   :qid @query.17)))
                                :qid @query.16))))
                            :qid @query.14))))
                        :qid @query.12)))
                     :qid @query.11))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.append_swaps, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_395df1d01d2d9d9707edacc6e77001bd (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(58,50-64,48); use=FStar.Tactics.CanonCommSwaps.fst(58,50-64,48)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_395df1d01d2d9d9707edacc6e77001bd))
  :named refinement_kinding_Tm_refine_395df1d01d2d9d9707edacc6e77001bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(58,50-64,48); use=FStar.Tactics.CanonCommSwaps.fst(58,50-64,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x3))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48); use=FStar.Tactics.CanonCommSwaps.fst(62,2-64,48)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x3)))
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x4 @x5)))
        @x6
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_395df1d01d2d9d9707edacc6e77001bd))
  :named refinement_interpretation_Tm_refine_395df1d01d2d9d9707edacc6e77001bd))
; haseq for Tm_refine_395df1d01d2d9d9707edacc6e77001bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(58,50-64,48); use=FStar.Tactics.CanonCommSwaps.fst(58,50-64,48)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x1))))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_395df1d01d2d9d9707edacc6e77001bd))
  :named haseqTm_refine_395df1d01d2d9d9707edacc6e77001bd))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(58,70-60,17); use=FStar.Tactics.CanonCommSwaps.fst(58,70-58,75)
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
; Encoding query formula : forall (a: Prims.eqtype)
;   (xs: Prims.list a)
;   (ss1: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
;   (ss2: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
;   (a: Prims.eqtype)
;   (xs: Prims.list a)
;   (ss1: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
;   (ss2: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)) {ss1 << ss1})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.list a).
;     FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;     FStar.Tactics.CanonCommSwaps.apply_swaps xs (ss1 @ ss2) == pure_result ==>
;     (forall (pure_result: Prims.list a).
;         FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;         FStar.Tactics.CanonCommSwaps.apply_swaps xs ss1 == pure_result ==>
;         (forall (x: Prims.nat).
;             x < FStar.List.Tot.Base.length xs - 1 <==>
;             x < FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swaps xs ss1) - 1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec append_swaps’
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
   ;; def=FStar.Tactics.CanonCommSwaps.fst(58,0-64,48); use=FStar.Tactics.CanonCommSwaps.fst(58,0-64,48)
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Prims.list U_zero @x0))
       (HasType
        @x2
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x1))))
       (HasType
        @x3
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x1))))
       (HasType @x4 Prims.eqtype)
       (HasType @x5 (Prims.list U_zero @x4))
       (HasType
        @x6
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x4 @x5))))
       (HasType @x7 (Tm_refine_395df1d01d2d9d9707edacc6e77001bd @x4 @x5 @x0 @x1 @x6 @x2))
       (HasType @x8 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(59,11-59,22)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 (Prims.list U_zero @x4))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(59,11-59,22)
          (= (FStar.List.Tot.Base.length U_zero @x4 @x9) (FStar.List.Tot.Base.length U_zero @x4 @x5))
          ;; def=Prims.fst(160,41-160,42); use=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77)
          (=
           (FStar.Tactics.CanonCommSwaps.apply_swaps
            U_zero
            @x4
            @x5
            (FStar.List.Tot.Base.op_At
             U_zero
             (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x4 @x5))
             @x6
             @x7))
           @x9))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(59,54-59,65)
         (forall ((@x10 Term))
          (! (implies
            (and
             (HasType @x10 (Prims.list U_zero @x4))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(59,54-59,65)
             (=
              (FStar.List.Tot.Base.length U_zero @x4 @x10)
              (FStar.List.Tot.Base.length U_zero @x4 @x5))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(33,31-59,73); use=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77)
             (= (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x4 @x5 @x6) @x10))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(59,74-59,77); use=FStar.Tactics.CanonCommSwaps.fst(59,74-59,77)
            (forall ((@x11 Term))
             (! (implies
               (HasType @x11 Prims.nat)
               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(59,74-59,77)
               (or
                label_1
                ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(59,74-59,77)
                (iff
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(59,74-59,77)
                 (<
                  (BoxInt_proj_0 @x11)
                  (BoxInt_proj_0
                   (Prims.op_Subtraction (FStar.List.Tot.Base.length U_zero @x4 @x5) (BoxInt 1))))
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(59,74-59,77)
                 (<
                  (BoxInt_proj_0 @x11)
                  (BoxInt_proj_0
                   (Prims.op_Subtraction
                    (FStar.List.Tot.Base.length
                     U_zero
                     @x4
                     (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x4 @x5 @x6))
                    (BoxInt 1)))))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.append_swaps, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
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
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_1 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_1 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1))
; h : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_2 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_2
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_2 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_2))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_3 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_3
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_3))
; s : FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n) (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n))
(declare-fun x_6985cf7c71b6b6d8eae07d64b21c0d1e_4 () Term)
; binder_x_6985cf7c71b6b6d8eae07d64b21c0d1e_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_6985cf7c71b6b6d8eae07d64b21c0d1e_4
   (FStar.Tactics.CanonCommSwaps.swap
    (Prims.op_Addition
     (FStar.List.Tot.Base.length
      U_zero
      x_9cd1733a5204f989dbb2f01d5984df93_0
      x_b7e5de572d8603e64ece0cd9fa03750b_3)
     x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
  :named binder_x_6985cf7c71b6b6d8eae07d64b21c0d1e_4))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.CanonCommSwaps.lift_swap_cons (Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.CanonCommSwaps.lift_swap_cons@tok () Term)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (_: Prims.squash (n <= s)).
;     (* - Could not prove post-condition *)
;     s + 1 >= 0 /\ s + 1 < FStar.List.Tot.Base.length (h :: xs) + n - 1) /\
; (forall (p: Prims.pure_post Prims.unit).
;     n <= s /\
;     (forall (pure_result: Prims.unit).
;         FStar.Tactics.CanonCommSwaps.apply_swap_aux n (h :: xs) (s + 1) ==
;         h :: FStar.Tactics.CanonCommSwaps.apply_swap_aux n xs s ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;         (xs == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? xs) ==>
;           (forall (b: a) (b: Prims.list a).
;               xs == b :: b ==>
;               (forall (k: Prims.pure_post Prims.unit).
;                   (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                   (n < s == true ==>
;                     n + 1 >= 0 /\
;                     (forall (return_val: Prims.nat).
;                         return_val == n + 1 ==>
;                         (s < FStar.List.Tot.Base.length xs + n - 1 ==>
;                           s < FStar.List.Tot.Base.length b + (n + 1) - 1) /\ b << xs /\
;                         (forall (any_result:
;                             FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n)).
;                             s == any_result ==>
;                             n + 1 <= s /\
;                             (forall (pure_result: Prims.unit).
;                                 FStar.Tactics.CanonCommSwaps.apply_swap_aux (n + 1) (b :: b) (s + 1) ==
;                                 b :: FStar.Tactics.CanonCommSwaps.apply_swap_aux (n + 1) b s ==>
;                                 k pure_result)))) /\
;                   (~(n < s = true) ==>
;                     (forall (b: Prims.bool).
;                         n < s == b ==> (forall (any_result: Prims.unit). k any_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lift_swap_cons’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
    (forall ((@x0 Term))
     (! (implies
       (HasType
        @x0
        (Prims.squash
         (Prims.b2t
          (Prims.op_LessThanOrEqual
           x_bb4e1c9af0265270f8e7a5f250f730e2_1
           x_6985cf7c71b6b6d8eae07d64b21c0d1e_4))))
       ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
         (>=
          (BoxInt_proj_0 (Prims.op_Addition x_6985cf7c71b6b6d8eae07d64b21c0d1e_4 (BoxInt 1)))
          (BoxInt_proj_0 (BoxInt 0))))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
        (or
         label_2
         ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
         (<
          (BoxInt_proj_0 (Prims.op_Addition x_6985cf7c71b6b6d8eae07d64b21c0d1e_4 (BoxInt 1)))
          (BoxInt_proj_0
           (Prims.op_Subtraction
            (Prims.op_Addition
             (FStar.List.Tot.Base.length
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              (Prims.Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_2
               x_b7e5de572d8603e64ece0cd9fa03750b_3))
             x_bb4e1c9af0265270f8e7a5f250f730e2_1)
            (BoxInt 1)))))))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(67,12-67,18); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
        (<=
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
         (BoxInt_proj_0 x_6985cf7c71b6b6d8eae07d64b21c0d1e_4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_3 (HasType @x1 Prims.unit))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(68,11-68,73); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
            (or
             label_4
             ;; def=FStar.Tactics.CanonCommSwaps.fst(68,11-68,73); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
             (=
              (FStar.Tactics.CanonCommSwaps.apply_swap_aux
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_bb4e1c9af0265270f8e7a5f250f730e2_1
               (Prims.Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_157b99e815dc43d99415725267e9c452_2
                x_b7e5de572d8603e64ece0cd9fa03750b_3)
               (Prims.op_Addition x_6985cf7c71b6b6d8eae07d64b21c0d1e_4 (BoxInt 1)))
              (Prims.Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_2
               (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_bb4e1c9af0265270f8e7a5f250f730e2_1
                x_b7e5de572d8603e64ece0cd9fa03750b_3
                x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
             (ApplyTT @x0 @x1)))
          :qid @query.2)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.4)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-66,52); use=FStar.Tactics.CanonCommSwaps.fst(71,8-71,10)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-66,52); use=FStar.Tactics.CanonCommSwaps.fst(71,8-71,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-66,52); use=FStar.Tactics.CanonCommSwaps.fst(71,8-71,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_3)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-66,52); use=FStar.Tactics.CanonCommSwaps.fst(71,8-71,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-66,52); use=FStar.Tactics.CanonCommSwaps.fst(71,8-71,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_3))))
            label_5)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-72,6); use=FStar.Tactics.CanonCommSwaps.fst(71,8-72,6)
            (=
             x_b7e5de572d8603e64ece0cd9fa03750b_3
             (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                (ApplyTT @x1 @x2)))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-66,52); use=FStar.Tactics.CanonCommSwaps.fst(71,8-71,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_3)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(66,50-73,9); use=FStar.Tactics.CanonCommSwaps.fst(71,8-73,9)
                   (=
                    x_b7e5de572d8603e64ece0cd9fa03750b_3
                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                  ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                      ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                      (forall ((@x5 Term))
                       (! (implies
                         ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                         (Valid
                          ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                          (ApplyTT @x1 @x5))
                         ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                          (ApplyTT @x4 @x5)))
                        :weight 0
                        :pattern ((ApplyTT @x4 @x5))
                        :qid @query.9)))
                     ;; def=Prims.fst(355,2-355,39); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                     (and
                      (implies
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(73,16-73,21); use=FStar.Tactics.CanonCommSwaps.fst(73,16-73,21)
                       (=
                        (Prims.op_LessThan
                         x_bb4e1c9af0265270f8e7a5f250f730e2_1
                         x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)
                        (BoxBool true))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                       (and
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(73,42-73,49)
                        (or
                         label_6
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(73,42-73,49)
                         (>=
                          (BoxInt_proj_0
                           (Prims.op_Addition x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1)))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Prims.nat)
                            ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                            (=
                             @x5
                             (Prims.op_Addition x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1))))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                           (and
                            (implies
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(73,55-73,56)
                             (<
                              (BoxInt_proj_0 x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)
                              (BoxInt_proj_0
                               (Prims.op_Subtraction
                                (Prims.op_Addition
                                 (FStar.List.Tot.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_3)
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                                (BoxInt 1))))
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(73,55-73,56)
                             (or
                              label_7
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(73,55-73,56)
                              (<
                               (BoxInt_proj_0 x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)
                               (BoxInt_proj_0
                                (Prims.op_Subtraction
                                 (Prims.op_Addition
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x3)
                                  (Prims.op_Addition x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1)))
                                 (BoxInt 1))))))
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(73,55-73,56)
                            (or
                             label_8
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(73,55-73,56)
                             (Valid
                              ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(73,55-73,56)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               @x3
                               x_b7e5de572d8603e64ece0cd9fa03750b_3)))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                            (forall ((@x6 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x6
                                 (FStar.Tactics.CanonCommSwaps.swap
                                  (Prims.op_Addition
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b7e5de572d8603e64ece0cd9fa03750b_3)
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                                ;; def=FStar.Tactics.CanonCommSwaps.fst(66,62-66,63); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                                (= x_6985cf7c71b6b6d8eae07d64b21c0d1e_4 @x6))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                               (and
                                ;; def=FStar.Tactics.CanonCommSwaps.fst(67,12-67,18); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                                (or
                                 label_9
                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(67,12-67,18); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                                 (<=
                                  (BoxInt_proj_0
                                   (Prims.op_Addition
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                    (BoxInt 1)))
                                  (BoxInt_proj_0 x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                                (forall ((@x7 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 Prims.unit)
                                    ;; def=FStar.Tactics.CanonCommSwaps.fst(68,11-68,73); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                                    (=
                                     (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      (Prims.op_Addition
                                       x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                       (BoxInt 1))
                                      (Prims.Cons
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       @x2
                                       @x3)
                                      (Prims.op_Addition
                                       x_6985cf7c71b6b6d8eae07d64b21c0d1e_4
                                       (BoxInt 1)))
                                     (Prims.Cons
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x2
                                      (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       (Prims.op_Addition
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                        (BoxInt 1))
                                       @x3
                                       x_6985cf7c71b6b6d8eae07d64b21c0d1e_4))))
                                   ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                                   (Valid
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(73,27-73,41)
                                    (ApplyTT @x4 @x7)))
                                  :qid @query.12))))
                              :qid @query.11))))
                          :qid @query.10))))
                      (implies
                       ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                       (not
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(73,16-73,21); use=FStar.Tactics.CanonCommSwaps.fst(73,16-73,21)
                        (=
                         (Prims.op_LessThan
                          x_bb4e1c9af0265270f8e7a5f250f730e2_1
                          x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)
                         (BoxBool true)))
                       ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.bool)
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(73,13-73,56); use=FStar.Tactics.CanonCommSwaps.fst(73,13-73,56)
                           (=
                            (Prims.op_LessThan
                             x_bb4e1c9af0265270f8e7a5f250f730e2_1
                             x_6985cf7c71b6b6d8eae07d64b21c0d1e_4)
                            @x5))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                          (forall ((@x6 Term))
                           (! (implies
                             (HasType @x6 Prims.unit)
                             ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                             (Valid
                              ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
                              (ApplyTT @x4 @x6)))
                            :qid @query.14)))
                         :qid @query.13)))))
                    :qid @query.8)))
                 :qid @query.7)))
              :qid @query.6)))))
         :qid @query.3)))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.lift_swap_cons, 1)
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
(declare-fun Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(66,62-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,62-73,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685))
  :named refinement_kinding_Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(66,62-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,62-73,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length U_zero @x2 @x4) @x6)))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
       (Prims.precedes U_zero U_zero (Prims.list U_zero @x2) (Prims.list U_zero @x3) @x4 @x5))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685))
  :named refinement_interpretation_Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685))
; haseq for Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(66,62-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,62-73,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x0 @x1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Tactics.CanonCommSwaps.swap
        (Prims.op_Addition (FStar.List.Tot.Base.length U_zero @x0 @x2) @x4)))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8d7c5de6d95002c21c2b0206fe3d685))
  :named haseqTm_refine_b8d7c5de6d95002c21c2b0206fe3d685))
; Encoding query formula : (forall (a: Prims.eqtype) (n: Prims.nat) (h: a) (xs: Prims.list a).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *)
;     FStar.List.Tot.Base.length xs + n >= 0) /\
; (forall (a: Prims.eqtype)
;     (n: Prims.nat)
;     (h: a)
;     (xs: Prims.list a)
;     (s: FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n)).
;     (forall (a: Prims.eqtype) (n: Prims.nat) (h: a) (xs: Prims.list a).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         FStar.List.Tot.Base.length xs + n >= 0) /\
;     (forall (a: Prims.eqtype)
;         (n: Prims.nat)
;         (h: a)
;         (xs: Prims.list a)
;         (s: FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs + n) {xs << xs})
;         (_: Prims.squash (n <= s)).
;         (* - Could not prove post-condition *)
;         s + 1 >= 0 /\ s + 1 < FStar.List.Tot.Base.length (h :: xs) + n - 1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lift_swap_cons’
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
   ;; def=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56)
   (and
    ;; def=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        (HasType @x1 Prims.nat)
        (HasType @x2 @x0)
        (HasType @x3 (Prims.list U_zero @x0)))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(66,69-66,84)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(71,2-73,56)
        (>=
         (BoxInt_proj_0 (Prims.op_Addition (FStar.List.Tot.Base.length U_zero @x0 @x3) @x1))
         (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        (HasType @x1 Prims.nat)
        (HasType @x2 @x0)
        (HasType @x3 (Prims.list U_zero @x0))
        (HasType
         @x4
         (FStar.Tactics.CanonCommSwaps.swap
          (Prims.op_Addition (FStar.List.Tot.Base.length U_zero @x0 @x3) @x1))))
       ;; def=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56)
       (and
        ;; def=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56)
        (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x5 Prims.eqtype)
            (HasType @x6 Prims.nat)
            (HasType @x7 @x5)
            (HasType @x8 (Prims.list U_zero @x5)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(66,69-66,84)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(66,69-66,84)
            (>=
             (BoxInt_proj_0 (Prims.op_Addition (FStar.List.Tot.Base.length U_zero @x5 @x8) @x6))
             (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.2))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56); use=FStar.Tactics.CanonCommSwaps.fst(66,0-73,56)
        (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
         (! (implies
           (and
            (HasType @x5 Prims.eqtype)
            (HasType @x6 Prims.nat)
            (HasType @x7 @x5)
            (HasType @x8 (Prims.list U_zero @x5))
            (HasType @x9 (Tm_refine_b8d7c5de6d95002c21c2b0206fe3d685 @x5 @x0 @x8 @x3 @x6))
            (HasType @x10 (Prims.squash (Prims.b2t (Prims.op_LessThanOrEqual @x6 @x9)))))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
           (and
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
             (>= (BoxInt_proj_0 (Prims.op_Addition @x9 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
            (or
             label_4
             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(68,36-68,43)
             (<
              (BoxInt_proj_0 (Prims.op_Addition @x9 (BoxInt 1)))
              (BoxInt_proj_0
               (Prims.op_Subtraction
                (Prims.op_Addition
                 (FStar.List.Tot.Base.length U_zero @x5 (Prims.Cons U_zero @x5 @x7 @x8))
                 @x6)
                (BoxInt 1)))))))
          :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonCommSwaps.lift_swap_cons, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; h : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
; ss : FStar.Tactics.CanonCommSwaps.swaps_for xs (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
(declare-fun x_31a0d6a554902035de588634254ac031_3 () Term)
; binder_x_31a0d6a554902035de588634254ac031_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_31a0d6a554902035de588634254ac031_3
   (Prims.list
    U_zero
    (FStar.Tactics.CanonCommSwaps.swap
     (FStar.List.Tot.Base.length
      U_zero
      x_9cd1733a5204f989dbb2f01d5984df93_0
      x_b7e5de572d8603e64ece0cd9fa03750b_2))))
  :named binder_x_31a0d6a554902035de588634254ac031_3))
(declare-fun Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,55-88,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab8d4522df16ef052cdbae2d115c08b1))
  :named refinement_kinding_Tm_refine_ab8d4522df16ef052cdbae2d115c08b1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,55-88,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x3))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x3)))
        (Prims.list
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap
          (FStar.List.Tot.Base.length
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_2)))
        @x1
        x_31a0d6a554902035de588634254ac031_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ab8d4522df16ef052cdbae2d115c08b1))
  :named refinement_interpretation_Tm_refine_ab8d4522df16ef052cdbae2d115c08b1))
; haseq for Tm_refine_ab8d4522df16ef052cdbae2d115c08b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,55-88,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x0 @x1)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x1))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x0 @x1))))
    :qid haseqTm_refine_ab8d4522df16ef052cdbae2d115c08b1))
  :named haseqTm_refine_ab8d4522df16ef052cdbae2d115c08b1))
(declare-fun FStar.Tactics.CanonCommSwaps.lift_swaps_cons (Term Term Term Term) Term)

(declare-fun Tm_refine_b65e3d534edca03ac8474e35c5bd370a (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(75,80-75,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
  :named refinement_kinding_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(75,80-75,89)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap
         (FStar.List.Tot.Base.length U_zero @x2 (Prims.Cons U_zero @x2 @x3 @x4)))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53)
      (=
       (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 (Prims.Cons U_zero @x2 @x3 @x4) @x1)
       (Prims.Cons U_zero @x2 @x3 (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
  :named refinement_interpretation_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
; haseq for Tm_refine_b65e3d534edca03ac8474e35c5bd370a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(75,80-75,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap
         (FStar.List.Tot.Base.length U_zero @x0 (Prims.Cons U_zero @x0 @x1 @x2)))))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b65e3d534edca03ac8474e35c5bd370a))
  :named haseqTm_refine_b65e3d534edca03ac8474e35c5bd370a))
; h: a -> xs: list a -> ss: list (swap (length xs)) {ss << ss}   -> Pure (list (swap (length (h :: xs))))
(declare-fun Tm_arrow_23d9f59d775c298690e49981b47f1da1 () Term)
; kinding_Tm_arrow_23d9f59d775c298690e49981b47f1da1
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_23d9f59d775c298690e49981b47f1da1 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_23d9f59d775c298690e49981b47f1da1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,28-88,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_23d9f59d775c298690e49981b47f1da1)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_23d9f59d775c298690e49981b47f1da1))
    :qid FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_23d9f59d775c298690e49981b47f1da1))
  :named FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_23d9f59d775c298690e49981b47f1da1))
; interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,28-88,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_23d9f59d775c298690e49981b47f1da1)
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,28-88,5)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Prims.list U_zero @x1))
          (HasType @x4 (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x1 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)
          (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,28-88,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1.2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,28-88,5)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1.3))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(75,28-88,5)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_23d9f59d775c298690e49981b47f1da1))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_23d9f59d775c298690e49981b47f1da1))
(declare-fun FStar.Tactics.CanonCommSwaps.lift_swaps_cons@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.lift_swaps_cons@tok @x0) @x1) @x2)
      @x3)
     (FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.lift_swaps_cons@tok @x0) @x1) @x2)
       @x3))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       FStar.Tactics.CanonCommSwaps.lift_swaps_cons@tok
       Tm_arrow_23d9f59d775c298690e49981b47f1da1))
     ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.lift_swaps_cons@tok @x1) @x2) @x3)
         @x4)
        (FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x1 @x2 @x3 @x4))
       :pattern ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.1)))
    :pattern ((ApplyTT @x0 FStar.Tactics.CanonCommSwaps.lift_swaps_cons@tok))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Prims.list U_zero @x0))
      (HasType @x3 (Tm_refine_ab8d4522df16ef052cdbae2d115c08b1 @x0 @x2)))
     (HasType
      (FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3)
      (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
  :named typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
     (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid @kick_partial_app_f452a441d17320dc725555f303d4f27a))
  :named @kick_partial_app_f452a441d17320dc725555f303d4f27a))





















; Encoding query formula : (forall (p:
;     Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h ::
;                     xs))))).
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs)))).
;         FStar.Tactics.CanonCommSwaps.apply_swaps (h :: xs) pure_result ==
;         h :: FStar.Tactics.CanonCommSwaps.apply_swaps xs ss ==>
;         p pure_result) ==>
;     (forall (k:
;         Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h ::
;                         xs))))).
;         (forall (x:
;             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs)))).
;             {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match ss with
;                 | [] -> []
;                 | s :: st ->
;                   (s + 1) ::
;                   FStar.Tactics.CanonCommSwaps.lift_swaps_cons h
;                     (FStar.Tactics.CanonCommSwaps.apply_swap xs s)
;                     st) ==>
;               (forall (return_val:
;                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs
;                             )))).
;                   return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (~(Nil? ss) /\ ~(Cons? ss) ==> Prims.l_False) /\
;         (ss == [] ==>
;           (forall (any_result:
;               Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs))))
;             .
;               k any_result)) /\
;         (~(Nil? ss) ==>
;           (forall (b: FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;               (b: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;               ss == b :: b ==>
;               (b < FStar.List.Tot.Base.length xs - 1 ==> b < FStar.List.Tot.Base.length xs + 0 - 1) /\
;               (forall (any_result:
;                   FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)).
;                   b == any_result ==>
;                   0 <= b /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.Tactics.CanonCommSwaps.apply_swap_aux 0 (h :: xs) (b + 1) ==
;                       h :: FStar.Tactics.CanonCommSwaps.apply_swap_aux 0 xs b ==>
;                       (b < FStar.List.Tot.Base.length xs - 1 ==>
;                         b < FStar.List.Tot.Base.length xs + 0 - 1) /\
;                       (forall (any_result:
;                           FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)).
;                           b == any_result ==>
;                           (forall (pure_result: Prims.list a).
;                               FStar.List.Tot.Base.length pure_result ==
;                               FStar.List.Tot.Base.length xs ==>
;                               FStar.Tactics.CanonCommSwaps.apply_swap xs b == pure_result ==>
;                               (forall (any_result: Prims.list a).
;                                   h :: FStar.Tactics.CanonCommSwaps.apply_swap xs b == any_result ==>
;                                   (forall (any_result: Type0).
;                                       FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (
;                                               h :: FStar.Tactics.CanonCommSwaps.apply_swap xs b)) ==
;                                       any_result ==>
;                                       b + 1 >= 0 /\
;                                       b + 1 <
;                                       FStar.List.Tot.Base.length (h ::
;                                           FStar.Tactics.CanonCommSwaps.apply_swap xs b) -
;                                       1 /\
;                                       (forall (return_val:
;                                           FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                                 (h :: FStar.Tactics.CanonCommSwaps.apply_swap xs b)))
;                                         .
;                                           return_val == b + 1 ==>
;                                           (b < FStar.List.Tot.Base.length xs - 1 ==>
;                                             b < FStar.List.Tot.Base.length xs + 0 - 1) /\
;                                           (forall (any_result:
;                                               FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                                     xs)).
;                                               b == any_result ==>
;                                               (forall (pure_result: Prims.list a).
;                                                   FStar.List.Tot.Base.length pure_result ==
;                                                   FStar.List.Tot.Base.length xs ==>
;                                                   FStar.Tactics.CanonCommSwaps.apply_swap xs b ==
;                                                   pure_result ==>
;                                                   (forall (x: Prims.nat).
;                                                       x < FStar.List.Tot.Base.length xs - 1 <==>
;                                                       x <
;                                                       FStar.List.Tot.Base.length (FStar.Tactics.CanonCommSwaps.apply_swap
;                                                             xs
;                                                             b) -
;                                                       1) /\ b << ss /\
;                                                   (forall (any_result:
;                                                       Prims.list (FStar.Tactics.CanonCommSwaps.swap (
;                                                               FStar.List.Tot.Base.length xs))).
;                                                       b == any_result ==>
;                                                       (forall (pure_result:
;                                                           Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                 (FStar.List.Tot.Base.length (h ::
;                                                                       FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                         xs
;                                                                         b)))).
;                                                           FStar.Tactics.CanonCommSwaps.apply_swaps (h ::
;                                                               FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                 xs
;                                                                 b)
;                                                             pure_result ==
;                                                           h ::
;                                                           FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                 xs
;                                                                 b)
;                                                             b ==>
;                                                           FStar.Tactics.CanonCommSwaps.lift_swaps_cons
;                                                             h
;                                                             (FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                 xs
;                                                                 b)
;                                                             b ==
;                                                           pure_result ==>
;                                                           (forall (any_result:
;                                                               Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                     (FStar.List.Tot.Base.length (h ::
;                                                                           FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                             xs
;                                                                             b)))).
;                                                               (b + 1) ::
;                                                               FStar.Tactics.CanonCommSwaps.lift_swaps_cons
;                                                                 h
;                                                                 (FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                     xs
;                                                                     b)
;                                                                 b ==
;                                                               any_result ==>
;                                                               (forall (x: Prims.nat).
;                                                                   x <
;                                                                   FStar.List.Tot.Base.length (h ::
;                                                                       FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                         xs
;                                                                         b) -
;                                                                   1 <==>
;                                                                   x <
;                                                                   FStar.List.Tot.Base.length (h ::
;                                                                       xs) -
;                                                                   1) /\
;                                                               (forall (return_val:
;                                                                   Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                         (FStar.List.Tot.Base.length (
;                                                                               h :: xs)))).
;                                                                   return_val ==
;                                                                   (b + 1) ::
;                                                                   FStar.Tactics.CanonCommSwaps.lift_swaps_cons
;                                                                     h
;                                                                     (FStar.Tactics.CanonCommSwaps.apply_swap
;                                                                         xs
;                                                                         b)
;                                                                     b ==>
;                                                                   k return_val))))))))))))))))) /\
; (forall (p:
;     Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h ::
;                     xs))))).
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs)))).
;         FStar.Tactics.CanonCommSwaps.apply_swaps (h :: xs) pure_result ==
;         h :: FStar.Tactics.CanonCommSwaps.apply_swaps xs ss ==>
;         p pure_result) ==>
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs)))).
;         FStar.Tactics.CanonCommSwaps.apply_swaps (h :: xs) pure_result ==
;         h :: FStar.Tactics.CanonCommSwaps.apply_swaps xs ss ==>
;         pure_result ==
;         (match ss with
;           | [] -> []
;           | s :: st ->
;             (s + 1) ::
;             FStar.Tactics.CanonCommSwaps.lift_swaps_cons h
;               (FStar.Tactics.CanonCommSwaps.apply_swap xs s)
;               st) ==>
;         (forall (return_val:
;             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length (h :: xs)))).
;             return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lift_swaps_cons’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Prims.list
           U_zero
           (FStar.Tactics.CanonCommSwaps.swap
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (Prims.Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_157b99e815dc43d99415725267e9c452_1
              x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or
             label_1
             (HasType
              @x1
              (Prims.list
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 (Prims.Cons
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_157b99e815dc43d99415725267e9c452_1
                  x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (or
             label_2
             ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
             (=
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (Prims.Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_157b99e815dc43d99415725267e9c452_1
                x_b7e5de572d8603e64ece0cd9fa03750b_2)
               @x1)
              (Prims.Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_1
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                x_31a0d6a554902035de588634254ac031_3)))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
             (ApplyTT @x0 @x1)))
          :qid @query.1)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.pure_post
             U_zero
             (Prims.list
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                (Prims.Cons
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_157b99e815dc43d99415725267e9c452_1
                 x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
           (forall ((@x2 Term))
            (! (implies
              (implies
               ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
               (=
                @x2
                (let ((@lb3 x_31a0d6a554902035de588634254ac031_3))
                 (ite
                  (is-Prims.Nil @lb3)
                  (Prims.Nil
                   U_zero
                   (FStar.Tactics.CanonCommSwaps.swap
                    (FStar.List.Tot.Base.length
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (Prims.Cons
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_157b99e815dc43d99415725267e9c452_1
                      x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                  (ite
                   (is-Prims.Cons @lb3)
                   (Prims.Cons
                    U_zero
                    (FStar.Tactics.CanonCommSwaps.swap
                     (FStar.List.Tot.Base.length
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (Prims.Cons
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_157b99e815dc43d99415725267e9c452_1
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                         x_b7e5de572d8603e64ece0cd9fa03750b_2)
                        (Prims.Cons_@hd @lb3)))))
                    (Prims.op_Addition (Prims.Cons_@hd @lb3) (BoxInt 1))
                    (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_157b99e815dc43d99415725267e9c452_1
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                        x_9cd1733a5204f989dbb2f01d5984df93_0)
                       x_b7e5de572d8603e64ece0cd9fa03750b_2)
                      (Prims.Cons_@hd @lb3))
                     (Prims.Cons_@tl @lb3)))
                   Tm_unit))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.list
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       (Prims.Cons
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_157b99e815dc43d99415725267e9c452_1
                        x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x3 @x2))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x0 @x3)))
                 :qid @query.4)))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-75,57); use=FStar.Tactics.CanonCommSwaps.fst(82,8-82,10)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-75,57); use=FStar.Tactics.CanonCommSwaps.fst(82,8-82,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-75,57); use=FStar.Tactics.CanonCommSwaps.fst(82,8-82,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_2))
                x_31a0d6a554902035de588634254ac031_3)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-75,57); use=FStar.Tactics.CanonCommSwaps.fst(82,8-82,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-75,57); use=FStar.Tactics.CanonCommSwaps.fst(82,8-82,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_2))
                x_31a0d6a554902035de588634254ac031_3))))
            label_3)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-83,6); use=FStar.Tactics.CanonCommSwaps.fst(82,8-83,6)
            (=
             x_31a0d6a554902035de588634254ac031_3
             (Prims.Nil
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (forall ((@x2 Term))
             (! (implies
               (HasType
                @x2
                (Prims.list
                 U_zero
                 (FStar.Tactics.CanonCommSwaps.swap
                  (FStar.List.Tot.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   (Prims.Cons
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_157b99e815dc43d99415725267e9c452_1
                    x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                (ApplyTT @x1 @x2)))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-75,57); use=FStar.Tactics.CanonCommSwaps.fst(82,8-82,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_2))
               x_31a0d6a554902035de588634254ac031_3)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (forall ((@x2 Term))
             (! (implies
               (HasType
                @x2
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_2)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.list
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-84,9); use=FStar.Tactics.CanonCommSwaps.fst(82,8-84,9)
                   (=
                    x_31a0d6a554902035de588634254ac031_3
                    (Prims.Cons
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_2))
                     @x2
                     @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                  (and
                   (implies
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(86,28-86,29)
                    (<
                     (BoxInt_proj_0 @x2)
                     (BoxInt_proj_0
                      (Prims.op_Subtraction
                       (FStar.List.Tot.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b7e5de572d8603e64ece0cd9fa03750b_2)
                       (BoxInt 1))))
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(86,28-86,29)
                    (or
                     label_4
                     ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(86,28-86,29)
                     (<
                      (BoxInt_proj_0 @x2)
                      (BoxInt_proj_0
                       (Prims.op_Subtraction
                        (Prims.op_Addition
                         (FStar.List.Tot.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_b7e5de572d8603e64ece0cd9fa03750b_2)
                         (BoxInt 0))
                        (BoxInt 1))))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType
                        @x4
                        (FStar.Tactics.CanonCommSwaps.swap
                         (FStar.List.Tot.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(66,62-84,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                       (= @x2 @x4))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(86,6-86,20)
                      (and
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(67,12-67,18); use=FStar.Tactics.CanonCommSwaps.fst(86,6-86,20)
                       (or
                        label_5
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(67,12-67,18); use=FStar.Tactics.CanonCommSwaps.fst(86,6-86,20)
                        (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x2)))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(86,6-86,20)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.unit)
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(68,11-68,73); use=FStar.Tactics.CanonCommSwaps.fst(86,6-86,20)
                           (=
                            (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                             U_zero
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             (BoxInt 0)
                             (Prims.Cons
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_157b99e815dc43d99415725267e9c452_1
                              x_b7e5de572d8603e64ece0cd9fa03750b_2)
                             (Prims.op_Addition @x2 (BoxInt 1)))
                            (Prims.Cons
                             U_zero
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_157b99e815dc43d99415725267e9c452_1
                             (FStar.Tactics.CanonCommSwaps.apply_swap_aux
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              (BoxInt 0)
                              x_b7e5de572d8603e64ece0cd9fa03750b_2
                              @x2))))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                          (and
                           (implies
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,49-87,50)
                            (<
                             (BoxInt_proj_0 @x2)
                             (BoxInt_proj_0
                              (Prims.op_Subtraction
                               (FStar.List.Tot.Base.length
                                U_zero
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_b7e5de572d8603e64ece0cd9fa03750b_2)
                               (BoxInt 1))))
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,49-87,50)
                            (or
                             label_6
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,49-87,50)
                             (<
                              (BoxInt_proj_0 @x2)
                              (BoxInt_proj_0
                               (Prims.op_Subtraction
                                (Prims.op_Addition
                                 (FStar.List.Tot.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                 (BoxInt 0))
                                (BoxInt 1))))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType
                                @x6
                                (FStar.Tactics.CanonCommSwaps.swap
                                 (FStar.List.Tot.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-84,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                               (= @x2 @x6))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(87,35-87,45)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(87,35-87,45)
                                  (=
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7)
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                  ;; def=Prims.fst(578,20-578,22); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                  (=
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                    @x2)
                                   @x7))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x8
                                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                     ;; def=FStar.Tactics.CanonCommSwaps.fst(55,33-75,97); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                     (=
                                      (Prims.Cons
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_157b99e815dc43d99415725267e9c452_1
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                                         x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                        @x2))
                                      @x8))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 (Tm_type U_zero))
                                        ;; def=Prims.fst(576,11-576,12); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                        (=
                                         (FStar.Tactics.CanonCommSwaps.swap
                                          (FStar.List.Tot.Base.length
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           (Prims.Cons
                                            U_zero
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_157b99e815dc43d99415725267e9c452_1
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                               x_9cd1733a5204f989dbb2f01d5984df93_0)
                                              x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                             @x2))))
                                         @x9))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                       (and
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,13)
                                        (or
                                         label_7
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,13)
                                         (>=
                                          (BoxInt_proj_0 (Prims.op_Addition @x2 (BoxInt 1)))
                                          (BoxInt_proj_0 (BoxInt 0))))
                                        ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,13)
                                        (or
                                         label_8
                                         ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,13)
                                         (<
                                          (BoxInt_proj_0 (Prims.op_Addition @x2 (BoxInt 1)))
                                          (BoxInt_proj_0
                                           (Prims.op_Subtraction
                                            (FStar.List.Tot.Base.length
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             (Prims.Cons
                                              U_zero
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_157b99e815dc43d99415725267e9c452_1
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                               @x2)))
                                            (BoxInt 1)))))
                                        ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x10
                                             (FStar.Tactics.CanonCommSwaps.swap
                                              (FStar.List.Tot.Base.length
                                               U_zero
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               (Prims.Cons
                                                U_zero
                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                x_157b99e815dc43d99415725267e9c452_1
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                    U_zero)
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                  x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                 @x2)))))
                                            ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                            (= @x10 (Prims.op_Addition @x2 (BoxInt 1))))
                                           ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                           (and
                                            (implies
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,49-87,50)
                                             (<
                                              (BoxInt_proj_0 @x2)
                                              (BoxInt_proj_0
                                               (Prims.op_Subtraction
                                                (FStar.List.Tot.Base.length
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                (BoxInt 1))))
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,49-87,50)
                                             (or
                                              label_9
                                              ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,49-87,50)
                                              (<
                                               (BoxInt_proj_0 @x2)
                                               (BoxInt_proj_0
                                                (Prims.op_Subtraction
                                                 (Prims.op_Addition
                                                  (FStar.List.Tot.Base.length
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                  (BoxInt 0))
                                                 (BoxInt 1))))))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x11
                                                 (FStar.Tactics.CanonCommSwaps.swap
                                                  (FStar.List.Tot.Base.length
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                                                ;; def=FStar.Tactics.CanonCommSwaps.fst(22,54-84,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                (= @x2 @x11))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(87,35-87,45)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x12
                                                    (Prims.list
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(24,38-24,60); use=FStar.Tactics.CanonCommSwaps.fst(87,35-87,45)
                                                   (=
                                                    (FStar.List.Tot.Base.length
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     @x12)
                                                    (FStar.List.Tot.Base.length
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(75,43-87,51); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                   (=
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                        U_zero)
                                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                      x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                     @x2)
                                                    @x12))
                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                  (and
                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (HasType @x13 Prims.nat)
                                                      ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                      (or
                                                       label_10
                                                       ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                       (iff
                                                        ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                        (<
                                                         (BoxInt_proj_0 @x13)
                                                         (BoxInt_proj_0
                                                          (Prims.op_Subtraction
                                                           (FStar.List.Tot.Base.length
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                           (BoxInt 1))))
                                                        ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                        (<
                                                         (BoxInt_proj_0 @x13)
                                                         (BoxInt_proj_0
                                                          (Prims.op_Subtraction
                                                           (FStar.List.Tot.Base.length
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                U_zero)
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                              x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                             @x2))
                                                           (BoxInt 1)))))))
                                                     :qid @query.17))
                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                   (or
                                                    label_11
                                                    ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                    (Valid
                                                     ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(87,52-87,54)
                                                     (Prims.precedes
                                                      U_zero
                                                      U_zero
                                                      (Prims.list
                                                       U_zero
                                                       (FStar.Tactics.CanonCommSwaps.swap
                                                        (FStar.List.Tot.Base.length
                                                         U_zero
                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                             U_zero)
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                           x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                          @x2))))
                                                      (Prims.list
                                                       U_zero
                                                       (FStar.Tactics.CanonCommSwaps.swap
                                                        (FStar.List.Tot.Base.length
                                                         U_zero
                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                         x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                                                      @x3
                                                      x_31a0d6a554902035de588634254ac031_3)))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x13
                                                        (Prims.list
                                                         U_zero
                                                         (FStar.Tactics.CanonCommSwaps.swap
                                                          (FStar.List.Tot.Base.length
                                                           U_zero
                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                           x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                                                       ;; def=FStar.Tactics.CanonCommSwaps.fst(75,55-84,9); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                       (= @x3 @x13))
                                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(87,16-87,31)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x14
                                                           (Prims.list
                                                            U_zero
                                                            (FStar.Tactics.CanonCommSwaps.swap
                                                             (FStar.List.Tot.Base.length
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              (Prims.Cons
                                                               U_zero
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                               x_157b99e815dc43d99415725267e9c452_1
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                   U_zero)
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                 x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                @x2))))))
                                                          ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(87,16-87,31)
                                                          (=
                                                           (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            (Prims.Cons
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             x_157b99e815dc43d99415725267e9c452_1
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                 U_zero)
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                               x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                              @x2))
                                                            @x14)
                                                           (Prims.Cons
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            x_157b99e815dc43d99415725267e9c452_1
                                                            (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                 U_zero)
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                               x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                              @x2)
                                                             @x3)))
                                                          ;; def=Prims.fst(578,20-578,22); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                          (=
                                                           (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            x_157b99e815dc43d99415725267e9c452_1
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                U_zero)
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                              x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                             @x2)
                                                            @x3)
                                                           @x14))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                         (forall ((@x15 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x15
                                                              (Prims.list
                                                               U_zero
                                                               (FStar.Tactics.CanonCommSwaps.swap
                                                                (FStar.List.Tot.Base.length
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 (Prims.Cons
                                                                  U_zero
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  x_157b99e815dc43d99415725267e9c452_1
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                      U_zero)
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                    x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                   @x2))))))
                                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(75,79-87,55); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                             (=
                                                              (Prims.Cons
                                                               U_zero
                                                               (FStar.Tactics.CanonCommSwaps.swap
                                                                (FStar.List.Tot.Base.length
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 (Prims.Cons
                                                                  U_zero
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  x_157b99e815dc43d99415725267e9c452_1
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                      U_zero)
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                    x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                   @x2))))
                                                               (Prims.op_Addition @x2 (BoxInt 1))
                                                               (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                x_157b99e815dc43d99415725267e9c452_1
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                    U_zero)
                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                  x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                 @x2)
                                                                @x3))
                                                              @x15))
                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                            (and
                                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(87,6-87,55); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,55)
                                                             (forall ((@x16 Term))
                                                              (! (implies
                                                                (HasType @x16 Prims.nat)
                                                                ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,55)
                                                                (or
                                                                 label_12
                                                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,55)
                                                                 (iff
                                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,55)
                                                                  (<
                                                                   (BoxInt_proj_0 @x16)
                                                                   (BoxInt_proj_0
                                                                    (Prims.op_Subtraction
                                                                     (FStar.List.Tot.Base.length
                                                                      U_zero
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                      (Prims.Cons
                                                                       U_zero
                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                       x_157b99e815dc43d99415725267e9c452_1
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                           U_zero)
                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                         x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                        @x2)))
                                                                     (BoxInt 1))))
                                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(87,6-87,55)
                                                                  (<
                                                                   (BoxInt_proj_0 @x16)
                                                                   (BoxInt_proj_0
                                                                    (Prims.op_Subtraction
                                                                     (FStar.List.Tot.Base.length
                                                                      U_zero
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                      (Prims.Cons
                                                                       U_zero
                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                       x_157b99e815dc43d99415725267e9c452_1
                                                                       x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                                                     (BoxInt 1)))))))
                                                               :qid @query.21))
                                                             ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                             (forall ((@x16 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x16
                                                                  (Prims.list
                                                                   U_zero
                                                                   (FStar.Tactics.CanonCommSwaps.swap
                                                                    (FStar.List.Tot.Base.length
                                                                     U_zero
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                     (Prims.Cons
                                                                      U_zero
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                      x_157b99e815dc43d99415725267e9c452_1
                                                                      x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
                                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                                 (=
                                                                  @x16
                                                                  (Prims.Cons
                                                                   U_zero
                                                                   (FStar.Tactics.CanonCommSwaps.swap
                                                                    (FStar.List.Tot.Base.length
                                                                     U_zero
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                     (Prims.Cons
                                                                      U_zero
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                      x_157b99e815dc43d99415725267e9c452_1
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                          U_zero)
                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                        x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                       @x2))))
                                                                   (Prims.op_Addition @x2 (BoxInt 1))
                                                                   (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    x_157b99e815dc43d99415725267e9c452_1
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (FStar.Tactics.CanonCommSwaps.apply_swap@tok
                                                                        U_zero)
                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                      x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                     @x2)
                                                                    @x3))))
                                                                ;; def=Prims.fst(322,46-322,58); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                                (Valid
                                                                 ;; def=Prims.fst(322,46-322,58); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
                                                                 (ApplyTT @x1 @x16)))
                                                               :qid @query.22))))
                                                           :qid @query.20)))
                                                        :qid @query.19)))
                                                     :qid @query.18))))
                                                 :qid @query.16)))
                                              :qid @query.15))))
                                          :qid @query.14))))
                                      :qid @query.13)))
                                   :qid @query.12)))
                                :qid @query.11)))
                             :qid @query.10))))
                         :qid @query.9))))
                     :qid @query.8))))
                 :qid @query.7)))
              :qid @query.6)))))
         :qid @query.2)))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Prims.list
           U_zero
           (FStar.Tactics.CanonCommSwaps.swap
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (Prims.Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_157b99e815dc43d99415725267e9c452_1
              x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or
             label_13
             (HasType
              @x1
              (Prims.list
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 (Prims.Cons
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_157b99e815dc43d99415725267e9c452_1
                  x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (or
             label_14
             ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
             (=
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (Prims.Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_157b99e815dc43d99415725267e9c452_1
                x_b7e5de572d8603e64ece0cd9fa03750b_2)
               @x1)
              (Prims.Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_1
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                x_31a0d6a554902035de588634254ac031_3)))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
             (ApplyTT @x0 @x1)))
          :qid @query.24)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.list
             U_zero
             (FStar.Tactics.CanonCommSwaps.swap
              (FStar.List.Tot.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (Prims.Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_157b99e815dc43d99415725267e9c452_1
                x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
           (=
            (FStar.Tactics.CanonCommSwaps.apply_swaps
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (Prims.Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_157b99e815dc43d99415725267e9c452_1
              x_b7e5de572d8603e64ece0cd9fa03750b_2)
             @x1)
            (Prims.Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_157b99e815dc43d99415725267e9c452_1
             (FStar.Tactics.CanonCommSwaps.apply_swaps
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_b7e5de572d8603e64ece0cd9fa03750b_2
              x_31a0d6a554902035de588634254ac031_3)))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-88,5); use=FStar.Tactics.CanonCommSwaps.fst(82,2-88,5)
           (=
            @x1
            (let ((@lb2 x_31a0d6a554902035de588634254ac031_3))
             (ite
              (is-Prims.Nil @lb2)
              (Prims.Nil
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 (Prims.Cons
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_157b99e815dc43d99415725267e9c452_1
                  x_b7e5de572d8603e64ece0cd9fa03750b_2))))
              (ite
               (is-Prims.Cons @lb2)
               (Prims.Cons
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  (Prims.Cons
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_157b99e815dc43d99415725267e9c452_1
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                     x_b7e5de572d8603e64ece0cd9fa03750b_2)
                    (Prims.Cons_@hd @lb2)))))
                (Prims.op_Addition (Prims.Cons_@hd @lb2) (BoxInt 1))
                (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_157b99e815dc43d99415725267e9c452_1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero)
                    x_9cd1733a5204f989dbb2f01d5984df93_0)
                   x_b7e5de572d8603e64ece0cd9fa03750b_2)
                  (Prims.Cons_@hd @lb2))
                 (Prims.Cons_@tl @lb2)))
               Tm_unit)))))
          ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType
               @x2
               (Prims.list
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  (Prims.Cons
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_157b99e815dc43d99415725267e9c452_1
                   x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
              ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
              (= @x2 @x1))
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
              (ApplyTT @x0 @x2)))
            :qid @query.26)))
         :qid @query.25)))
      :qid @query.23))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.lift_swaps_cons, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun FStar.Tactics.CanonCommSwaps.lift_swaps_cons (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented
 (Fuel Term Term Term Term)
 Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b65e3d534edca03ac8474e35c5bd370a (Term Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3)
     (FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern
     ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1)
     (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonCommSwaps.apply_swap @u0 @x1))
    :qid @kick_partial_app_f452a441d17320dc725555f303d4f27a))
  :named @kick_partial_app_f452a441d17320dc725555f303d4f27a))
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
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonCommSwaps.lift_swaps_cons
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 @x1)
      (HasType @x3 (Prims.list U_zero @x1))
      (HasType
       @x4
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x1 @x3)))))
     (=
      (FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Nil
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap
          (FStar.List.Tot.Base.length U_zero @x1 (Prims.Cons U_zero @x1 @x2 @x3))))
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          U_zero
          (FStar.Tactics.CanonCommSwaps.swap
           (FStar.List.Tot.Base.length
            U_zero
            @x1
            (Prims.Cons
             U_zero
             @x1
             @x2
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero) @x1) @x3)
              (Prims.Cons_@hd @lb5)))))
          (Prims.op_Addition (Prims.Cons_@hd @lb5) (BoxInt 1))
          (FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented
           @u0
           @x1
           @x2
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Tactics.CanonCommSwaps.apply_swap@tok U_zero) @x1) @x3)
            (Prims.Cons_@hd @lb5))
           (Prims.Cons_@tl @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
; haseq for Tm_refine_b65e3d534edca03ac8474e35c5bd370a
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(75,80-75,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap
         (FStar.List.Tot.Base.length U_zero @x0 (Prims.Cons U_zero @x0 @x1 @x2)))))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b65e3d534edca03ac8474e35c5bd370a))
  :named haseqTm_refine_b65e3d534edca03ac8474e35c5bd370a))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(75,80-75,89)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap
         (FStar.List.Tot.Base.length U_zero @x2 (Prims.Cons U_zero @x2 @x3 @x4)))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53)
      (=
       (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 (Prims.Cons U_zero @x2 @x3 @x4) @x1)
       (Prims.Cons U_zero @x2 @x3 (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
  :named refinement_interpretation_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(75,80-75,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
  :named refinement_kinding_Tm_refine_b65e3d534edca03ac8474e35c5bd370a))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 @x1)
      (HasType @x3 (Prims.list U_zero @x1))
      (HasType
       @x4
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x1 @x3)))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.lift_swaps_cons.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.lift_swaps_cons; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23); use=FStar.Tactics.CanonCommSwaps.fst(75,8-75,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Prims.list U_zero @x0))
      (HasType
       @x3
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x2)))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3)
      (Tm_refine_b65e3d534edca03ac8474e35c5bd370a @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.CanonCommSwaps.lift_swaps_cons @x0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
  :named typing_FStar.Tactics.CanonCommSwaps.lift_swaps_cons))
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
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; h : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_7d4b3951e58f454890032a3530101aa2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7d4b3951e58f454890032a3530101aa2))
  :named refinement_kinding_Tm_refine_7d4b3951e58f454890032a3530101aa2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      (or
       ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
       (Valid
        ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
       (and
        ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25); use=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25)
        (Valid
         ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25); use=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5)
        (or
         ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
         (Valid
          ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x3
           x_157b99e815dc43d99415725267e9c452_1))
         ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5)
         (and
          ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36); use=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36); use=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x3
            x_157b99e815dc43d99415725267e9c452_1))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7d4b3951e58f454890032a3530101aa2))
  :named refinement_interpretation_Tm_refine_7d4b3951e58f454890032a3530101aa2))
; haseq for Tm_refine_7d4b3951e58f454890032a3530101aa2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1))))
    :qid haseqTm_refine_7d4b3951e58f454890032a3530101aa2))
  :named haseqTm_refine_7d4b3951e58f454890032a3530101aa2))
(declare-fun FStar.Tactics.CanonCommSwaps.swap_to_front (Term Term Term) Term)

(declare-fun Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(90,60-90,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
  :named refinement_kinding_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(90,60-90,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x3))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22)
       (FStar.Tactics.CanonCommSwaps.equal_counts
        @x2
        @x3
        (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x3 @x1)))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x3 @x1)))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14)
      (=
       (FStar.List.Tot.Base.hd
        U_zero
        @x2
        (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x3 @x1))
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
  :named refinement_interpretation_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
; haseq for Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(90,60-90,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x1))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2))))
    :qid haseqTm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
  :named haseqTm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
; h: a -> xs: list a {a << a \/ a === a /\ (h << h \/ h === h /\ xs << xs)}   -> Pure (list (swap (length xs)))
(declare-fun Tm_arrow_7d314d504899e36541609a0f39c288e0 () Term)
; kinding_Tm_arrow_7d314d504899e36541609a0f39c288e0
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_7d314d504899e36541609a0f39c288e0 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_7d314d504899e36541609a0f39c288e0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_7d314d504899e36541609a0f39c288e0)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_7d314d504899e36541609a0f39c288e0))
    :qid FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_7d314d504899e36541609a0f39c288e0))
  :named FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_7d314d504899e36541609a0f39c288e0))
; interpretation_Tm_arrow_7d314d504899e36541609a0f39c288e0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7d314d504899e36541609a0f39c288e0)
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27)
          (>= (BoxInt_proj_0 (FStar.List.Tot.Base.count @x1 @x2 @x3)) (BoxInt_proj_0 (BoxInt 1)))
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_7d314d504899e36541609a0f39c288e0.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_7d314d504899e36541609a0f39c288e0.2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_7d314d504899e36541609a0f39c288e0.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_7d314d504899e36541609a0f39c288e0))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_7d314d504899e36541609a0f39c288e0))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_7d314d504899e36541609a0f39c288e0))
(declare-fun FStar.Tactics.CanonCommSwaps.swap_to_front@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.swap_to_front@tok @x0) @x1) @x2)
     (FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.swap_to_front@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.swap_to_front))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.swap_to_front))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       FStar.Tactics.CanonCommSwaps.swap_to_front@tok
       Tm_arrow_7d314d504899e36541609a0f39c288e0))
     ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.swap_to_front@tok @x1) @x2) @x3)
        (FStar.Tactics.CanonCommSwaps.swap_to_front @x1 @x2 @x3))
       :pattern ((FStar.Tactics.CanonCommSwaps.swap_to_front @x1 @x2 @x3))
       :qid function_token_typing_FStar.Tactics.CanonCommSwaps.swap_to_front.1)))
    :pattern ((ApplyTT @x0 FStar.Tactics.CanonCommSwaps.swap_to_front@tok))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.swap_to_front))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.swap_to_front))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27)
      (>= (BoxInt_proj_0 (FStar.List.Tot.Base.count @x0 @x1 @x2)) (BoxInt_proj_0 (BoxInt 1)))
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1)))
     (HasType
      (FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2)
      (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x2 @x1)))
    :pattern ((FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonCommSwaps.swap_to_front))
  :named typing_FStar.Tactics.CanonCommSwaps.swap_to_front))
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
(declare-fun Tm_refine_642b8f5d2bf2e5b2f90e77f342744420 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_642b8f5d2bf2e5b2f90e77f342744420 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_642b8f5d2bf2e5b2f90e77f342744420))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_642b8f5d2bf2e5b2f90e77f342744420)
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap
         (FStar.List.Tot.Base.length
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_b7e5de572d8603e64ece0cd9fa03750b_2))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
      (>=
       (BoxInt_proj_0
        (FStar.List.Tot.Base.count
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_1
         x_b7e5de572d8603e64ece0cd9fa03750b_2))
       (BoxInt_proj_0 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_642b8f5d2bf2e5b2f90e77f342744420))
    :qid refinement_interpretation_Tm_refine_642b8f5d2bf2e5b2f90e77f342744420))
  :named refinement_interpretation_Tm_refine_642b8f5d2bf2e5b2f90e77f342744420))
; haseq for Tm_refine_642b8f5d2bf2e5b2f90e77f342744420
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_642b8f5d2bf2e5b2f90e77f342744420))
   (Valid
    (Prims.hasEq
     U_zero
     (Prims.list
      U_zero
      (FStar.Tactics.CanonCommSwaps.swap
       (FStar.List.Tot.Base.length
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
  :named haseqTm_refine_642b8f5d2bf2e5b2f90e77f342744420))
; Encoding query formula : (forall (ss:
;     _:
;     Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;       {FStar.List.Tot.Base.count h xs >= 1}).
;     (* - Could not prove post-condition *)
;     forall (pure_result: Prims.list a).
;       FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;       FStar.Tactics.CanonCommSwaps.apply_swaps xs ss == pure_result ==>
;       FStar.Tactics.CanonCommSwaps.equal_counts xs pure_result /\ Cons? pure_result ==>
;       Cons? pure_result) /\
; (forall (p:
;     Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))))
;   .
;     FStar.List.Tot.Base.count h xs >= 1 /\
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;         FStar.Tactics.CanonCommSwaps.equal_counts xs
;           (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;         Cons? (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;         FStar.List.Tot.Base.hd (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) == h ==>
;         p pure_result) ==>
;     (forall (k:
;         Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs
;                     )))).
;         (forall (x: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;             {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match xs with
;                 | [] -> []
;                 | x :: xt ->
;                   (match x = h with
;                     | true -> []
;                     | _ ->
;                       FStar.Tactics.CanonCommSwaps.lift_swaps_cons x
;                         xt
;                         (FStar.Tactics.CanonCommSwaps.swap_to_front h xt) @
;                       [0])
;                   <:
;                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))) ==>
;               (forall (return_val:
;                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;                   return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;         (xs == [] ==>
;           (forall (any_result:
;               Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;               k any_result)) /\
;         (~(Nil? xs) ==>
;           (forall (b: a) (b: Prims.list a).
;               xs == b :: b ==>
;               (forall (k:
;                   Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                 xs)))).
;                   (forall (x:
;                       Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs)))
;                     .
;                       {:pattern Prims.guard_free (k x)}
;                       k x ==> k x) ==>
;                   (b = h == true ==>
;                     (forall (any_result:
;                         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs
;                               ))).
;                         k any_result)) /\
;                   (~(b = h = true) ==>
;                     (forall (b: Prims.bool).
;                         b = h == b ==>
;                         (a << a \/ (h << h \/ b << xs)) /\
;                         (forall (any_result: Prims.list a).
;                             b == any_result ==>
;                             FStar.List.Tot.Base.count h b >= 1 /\
;                             (forall (pure_result:
;                                 Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                           b))).
;                                 FStar.Tactics.CanonCommSwaps.equal_counts b
;                                   (FStar.Tactics.CanonCommSwaps.apply_swaps b pure_result) /\
;                                 Cons? (FStar.Tactics.CanonCommSwaps.apply_swaps b pure_result) /\
;                                 FStar.List.Tot.Base.hd (FStar.Tactics.CanonCommSwaps.apply_swaps b
;                                       pure_result) ==
;                                 h ==>
;                                 FStar.Tactics.CanonCommSwaps.swap_to_front h b == pure_result ==>
;                                 (forall (pure_result:
;                                     Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                               (b :: b)))).
;                                     FStar.Tactics.CanonCommSwaps.apply_swaps (b :: b) pure_result ==
;                                     b :: FStar.Tactics.CanonCommSwaps.apply_swaps b pure_result ==>
;                                     FStar.Tactics.CanonCommSwaps.lift_swaps_cons b b pure_result ==
;                                     pure_result ==>
;                                     0 < FStar.List.Tot.Base.length xs - 1 /\
;                                     (forall (any_result: Prims.int).
;                                         0 == any_result ==>
;                                         (forall (x: Prims.nat).
;                                             x < FStar.List.Tot.Base.length (b :: b) - 1 <==>
;                                             x < FStar.List.Tot.Base.length xs - 1) /\
;                                         (forall (any_result:
;                                             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                                       (b :: b)))).
;                                             pure_result == any_result ==>
;                                             (forall (pure_result: Prims.unit).
;                                                 FStar.Tactics.CanonCommSwaps.apply_swaps xs
;                                                   (pure_result @ [any_result]) ==
;                                                 FStar.Tactics.CanonCommSwaps.apply_swaps (FStar.Tactics.CanonCommSwaps.apply_swaps
;                                                       xs
;                                                       pure_result)
;                                                   [any_result] ==>
;                                                 (any_result < FStar.List.Tot.Base.length xs - 1 ==>
;                                                   any_result <
;                                                   FStar.List.Tot.Base.length (b :: b) - 1) /\
;                                                 (forall (any_result:
;                                                     FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                                           xs)).
;                                                     any_result == any_result ==>
;                                                     (forall (any_result:
;                                                         Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                               (FStar.List.Tot.Base.length (b :: b))))
;                                                       .
;                                                         [any_result] == any_result ==>
;                                                         (forall (any_result:
;                                                             Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                   (FStar.List.Tot.Base.length (b ::
;                                                                         b)))).
;                                                             pure_result @ [any_result] == any_result ==>
;                                                             (forall (x: Prims.nat).
;                                                                 x <
;                                                                 FStar.List.Tot.Base.length (b :: b) -
;                                                                 1 <==>
;                                                                 x <
;                                                                 FStar.List.Tot.Base.length xs - 1) /\
;                                                             (forall (return_val:
;                                                                 Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                       (FStar.List.Tot.Base.length xs
;                                                                       ))).
;                                                                 return_val ==
;                                                                 pure_result @ [any_result] ==>
;                                                                 k return_val))))))))))))))))) /\
; (forall (p:
;     Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))))
;   .
;     FStar.List.Tot.Base.count h xs >= 1 /\
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;         FStar.Tactics.CanonCommSwaps.equal_counts xs
;           (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;         Cons? (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;         FStar.List.Tot.Base.hd (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) == h ==>
;         p pure_result) ==>
;     FStar.List.Tot.Base.count h xs >= 1 /\
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;         FStar.Tactics.CanonCommSwaps.equal_counts xs
;           (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;         Cons? (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;         FStar.List.Tot.Base.hd (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) == h ==>
;         pure_result ==
;         (match xs with
;           | [] -> []
;           | x :: xt ->
;             (match x = h with
;               | true -> []
;               | _ ->
;                 FStar.Tactics.CanonCommSwaps.lift_swaps_cons x
;                   xt
;                   (FStar.Tactics.CanonCommSwaps.swap_to_front h xt) @
;                 [0])
;             <:
;             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))) ==>
;         (forall (return_val:
;             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;             return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec swap_to_front’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_642b8f5d2bf2e5b2f90e77f342744420)
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (=
            (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_2))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(93,8-93,30); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (=
            (FStar.Tactics.CanonCommSwaps.apply_swaps
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_2
             @x0)
            @x1)
           ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (Valid
            ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (FStar.Tactics.CanonCommSwaps.equal_counts
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_2
             @x1))
           ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)))
          ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.Tactics.CanonCommSwaps.fst(96,7-96,9)
          (or
           label_1
           ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Prims.list
           U_zero
           (FStar.Tactics.CanonCommSwaps.swap
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (>=
         (BoxInt_proj_0
          (FStar.List.Tot.Base.count
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_157b99e815dc43d99415725267e9c452_1
           x_b7e5de572d8603e64ece0cd9fa03750b_2))
         (BoxInt_proj_0 (BoxInt 1)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or
             label_2
             (HasType
              @x1
              (Prims.list
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (or
             label_3
             ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (Valid
              ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
              (FStar.Tactics.CanonCommSwaps.equal_counts
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                @x1))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (or
             label_4
             ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                @x1))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (or
             label_5
             ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (=
              (FStar.List.Tot.Base.hd
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                @x1))
              x_157b99e815dc43d99415725267e9c452_1)))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (ApplyTT @x0 @x1)))
          :qid @query.3)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.pure_post
             U_zero
             (Prims.list
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (forall ((@x2 Term))
            (! (implies
              (implies
               ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
               (=
                @x2
                (let ((@lb3 x_b7e5de572d8603e64ece0cd9fa03750b_2))
                 (ite
                  (is-Prims.Nil @lb3)
                  (Prims.Nil
                   U_zero
                   (FStar.Tactics.CanonCommSwaps.swap
                    (FStar.List.Tot.Base.length
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                  (ite
                   (is-Prims.Cons @lb3)
                   (let
                     ((@lb4
                       (Prims.op_Equality
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        (Prims.Cons_@hd @lb3)
                        x_157b99e815dc43d99415725267e9c452_1)))
                    (ite
                     (= @lb4 (BoxBool true))
                     (Prims.Nil
                      U_zero
                      (FStar.Tactics.CanonCommSwaps.swap
                       (FStar.List.Tot.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                     (FStar.List.Tot.Base.op_At
                      U_zero
                      (FStar.Tactics.CanonCommSwaps.swap
                       (FStar.List.Tot.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        (Prims.Cons
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         (Prims.Cons_@hd @lb3)
                         (Prims.Cons_@tl @lb3))))
                      (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       (Prims.Cons_@hd @lb3)
                       (Prims.Cons_@tl @lb3)
                       (FStar.Tactics.CanonCommSwaps.swap_to_front
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_157b99e815dc43d99415725267e9c452_1
                        (Prims.Cons_@tl @lb3)))
                      (Prims.Cons
                       U_zero
                       (FStar.Tactics.CanonCommSwaps.swap
                        (FStar.List.Tot.Base.length
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         (Prims.Cons
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          (Prims.Cons_@hd @lb3)
                          (Prims.Cons_@tl @lb3))))
                       (BoxInt 0)
                       (Prims.Nil
                        U_zero
                        (FStar.Tactics.CanonCommSwaps.swap
                         (FStar.List.Tot.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          (Prims.Cons
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           (Prims.Cons_@hd @lb3)
                           (Prims.Cons_@tl @lb3)))))))))
                   Tm_unit))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.list
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x3 @x2))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x0 @x3)))
                 :qid @query.6)))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.5)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-90,43); use=FStar.Tactics.CanonCommSwaps.fst(99,8-99,10)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-90,43); use=FStar.Tactics.CanonCommSwaps.fst(99,8-99,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-90,43); use=FStar.Tactics.CanonCommSwaps.fst(99,8-99,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-90,43); use=FStar.Tactics.CanonCommSwaps.fst(99,8-99,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-90,43); use=FStar.Tactics.CanonCommSwaps.fst(99,8-99,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2))))
            label_6)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-100,6); use=FStar.Tactics.CanonCommSwaps.fst(99,8-100,6)
            (=
             x_b7e5de572d8603e64ece0cd9fa03750b_2
             (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (forall ((@x2 Term))
             (! (implies
               (HasType
                @x2
                (Prims.list
                 U_zero
                 (FStar.Tactics.CanonCommSwaps.swap
                  (FStar.List.Tot.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                (ApplyTT @x1 @x2)))
              :qid @query.7)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-90,43); use=FStar.Tactics.CanonCommSwaps.fst(99,8-99,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-101,9); use=FStar.Tactics.CanonCommSwaps.fst(99,8-101,9)
                   (=
                    x_b7e5de572d8603e64ece0cd9fa03750b_2
                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                  ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType
                       @x4
                       (Prims.pure_post
                        U_zero
                        (Prims.list
                         U_zero
                         (FStar.Tactics.CanonCommSwaps.swap
                          (FStar.List.Tot.Base.length
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
                      ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                      (forall ((@x5 Term))
                       (! (implies
                         ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                         (Valid
                          ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                          (ApplyTT @x1 @x5))
                         ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                          (ApplyTT @x4 @x5)))
                        :weight 0
                        :pattern ((ApplyTT @x4 @x5))
                        :qid @query.11)))
                     ;; def=Prims.fst(355,2-355,39); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                     (and
                      (implies
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(103,9-103,14); use=FStar.Tactics.CanonCommSwaps.fst(103,9-103,14)
                       (=
                        (Prims.op_Equality
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         @x2
                         x_157b99e815dc43d99415725267e9c452_1)
                        (BoxBool true))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                       (forall ((@x5 Term))
                        (! (implies
                          (HasType
                           @x5
                           (Prims.list
                            U_zero
                            (FStar.Tactics.CanonCommSwaps.swap
                             (FStar.List.Tot.Base.length
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                           (ApplyTT @x4 @x5)))
                         :qid @query.12)))
                      (implies
                       ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                       (not
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(103,9-103,14); use=FStar.Tactics.CanonCommSwaps.fst(103,9-103,14)
                        (=
                         (Prims.op_Equality
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          @x2
                          x_157b99e815dc43d99415725267e9c452_1)
                         (BoxBool true)))
                       ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.bool)
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(103,9-111,7); use=FStar.Tactics.CanonCommSwaps.fst(103,9-111,7)
                           (=
                            (Prims.op_Equality
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             @x2
                             x_157b99e815dc43d99415725267e9c452_1)
                            @x5))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                          (and
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                           (or
                            label_7
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                            (Valid
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                             (Prims.precedes
                              (U_succ U_zero)
                              (U_succ U_zero)
                              Prims.eqtype
                              Prims.eqtype
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_9cd1733a5204f989dbb2f01d5984df93_0))
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                            (Valid
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                             (Prims.precedes
                              U_zero
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_157b99e815dc43d99415725267e9c452_1
                              x_157b99e815dc43d99415725267e9c452_1))
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                            (Valid
                             ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(106,33-106,35)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                              (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                              @x3
                              x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(90,41-101,9); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                               (= @x3 @x6))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                              (and
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                               (or
                                label_8
                                ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                                (>=
                                 (BoxInt_proj_0
                                  (FStar.List.Tot.Base.count
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_157b99e815dc43d99415725267e9c452_1
                                   @x3))
                                 (BoxInt_proj_0 (BoxInt 1))))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (Prims.list
                                     U_zero
                                     (FStar.Tactics.CanonCommSwaps.swap
                                      (FStar.List.Tot.Base.length
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       @x3))))
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                                   (Valid
                                    ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                                    (FStar.Tactics.CanonCommSwaps.equal_counts
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x3
                                     (FStar.Tactics.CanonCommSwaps.apply_swaps
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x3
                                      @x7)))
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                                   (BoxBool_proj_0
                                    (Prims.uu___is_Cons
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     (FStar.Tactics.CanonCommSwaps.apply_swaps
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x3
                                      @x7)))
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(106,17-106,30)
                                   (=
                                    (FStar.List.Tot.Base.hd
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     (FStar.Tactics.CanonCommSwaps.apply_swaps
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x3
                                      @x7))
                                    x_157b99e815dc43d99415725267e9c452_1)
                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(106,12-106,35); use=FStar.Tactics.CanonCommSwaps.fst(106,12-106,35)
                                   (=
                                    (FStar.Tactics.CanonCommSwaps.swap_to_front
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_157b99e815dc43d99415725267e9c452_1
                                     @x3)
                                    @x7))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(107,18-107,33)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x8
                                       (Prims.list
                                        U_zero
                                        (FStar.Tactics.CanonCommSwaps.swap
                                         (FStar.List.Tot.Base.length
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          (Prims.Cons
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           @x2
                                           @x3)))))
                                      ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(107,18-107,33)
                                      (=
                                       (FStar.Tactics.CanonCommSwaps.apply_swaps
                                        U_zero
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        (Prims.Cons
                                         U_zero
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         @x2
                                         @x3)
                                        @x8)
                                       (Prims.Cons
                                        U_zero
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        @x2
                                        (FStar.Tactics.CanonCommSwaps.apply_swaps
                                         U_zero
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         @x3
                                         @x7)))
                                      ;; def=FStar.Tactics.CanonCommSwaps.fst(107,12-107,41); use=FStar.Tactics.CanonCommSwaps.fst(107,12-107,41)
                                      (=
                                       (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        @x2
                                        @x3
                                        @x7)
                                       @x8))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                     (and
                                      ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(108,28-108,29)
                                      (or
                                       label_9
                                       ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(108,28-108,29)
                                       (<
                                        (BoxInt_proj_0 (BoxInt 0))
                                        (BoxInt_proj_0
                                         (Prims.op_Subtraction
                                          (FStar.List.Tot.Base.length
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                          (BoxInt 1)))))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType @x9 Prims.int)
                                          ;; def=FStar.Tactics.CanonCommSwaps.fst(108,12-108,29); use=FStar.Tactics.CanonCommSwaps.fst(108,12-108,29)
                                          (= (BoxInt 0) @x9))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                         (and
                                          ;; def=FStar.Tactics.CanonCommSwaps.fst(109,24-109,27); use=FStar.Tactics.CanonCommSwaps.fst(109,24-109,27)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (HasType @x10 Prims.nat)
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(109,24-109,27)
                                             (or
                                              label_10
                                              ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(109,24-109,27)
                                              (iff
                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(109,24-109,27)
                                               (<
                                                (BoxInt_proj_0 @x10)
                                                (BoxInt_proj_0
                                                 (Prims.op_Subtraction
                                                  (FStar.List.Tot.Base.length
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   (Prims.Cons
                                                    U_zero
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    @x2
                                                    @x3))
                                                  (BoxInt 1))))
                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(109,24-109,27)
                                               (<
                                                (BoxInt_proj_0 @x10)
                                                (BoxInt_proj_0
                                                 (Prims.op_Subtraction
                                                  (FStar.List.Tot.Base.length
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                  (BoxInt 1)))))))
                                            :qid @query.18))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x10
                                               (Prims.list
                                                U_zero
                                                (FStar.Tactics.CanonCommSwaps.swap
                                                 (FStar.List.Tot.Base.length
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  (Prims.Cons
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   @x2
                                                   @x3)))))
                                              ;; def=FStar.Tactics.CanonCommSwaps.fst(58,46-107,15); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                              (= @x8 @x10))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(109,8-109,20)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x11 Prims.unit)
                                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77); use=FStar.Tactics.CanonCommSwaps.fst(109,8-109,20)
                                                 (=
                                                  (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_b7e5de572d8603e64ece0cd9fa03750b_2
                                                   (FStar.List.Tot.Base.op_At
                                                    U_zero
                                                    (FStar.Tactics.CanonCommSwaps.swap
                                                     (FStar.List.Tot.Base.length
                                                      U_zero
                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                      x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                                    @x8
                                                    (Prims.Cons
                                                     U_zero
                                                     (FStar.Tactics.CanonCommSwaps.swap
                                                      (FStar.List.Tot.Base.length
                                                       U_zero
                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                       x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                                     @x9
                                                     (Prims.Nil
                                                      U_zero
                                                      (FStar.Tactics.CanonCommSwaps.swap
                                                       (FStar.List.Tot.Base.length
                                                        U_zero
                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                        x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                                                  (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                    U_zero
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_b7e5de572d8603e64ece0cd9fa03750b_2
                                                    @x8)
                                                   (Prims.Cons
                                                    U_zero
                                                    (FStar.Tactics.CanonCommSwaps.swap
                                                     (FStar.List.Tot.Base.length
                                                      U_zero
                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                      x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                                    @x9
                                                    (Prims.Nil
                                                     U_zero
                                                     (FStar.Tactics.CanonCommSwaps.swap
                                                      (FStar.List.Tot.Base.length
                                                       U_zero
                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                       x_b7e5de572d8603e64ece0cd9fa03750b_2)))))))
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                (and
                                                 (implies
                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,15-110,16)
                                                  (<
                                                   (BoxInt_proj_0 @x9)
                                                   (BoxInt_proj_0
                                                    (Prims.op_Subtraction
                                                     (FStar.List.Tot.Base.length
                                                      U_zero
                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                      x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                     (BoxInt 1))))
                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,15-110,16)
                                                  (or
                                                   label_11
                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,15-110,16)
                                                   (<
                                                    (BoxInt_proj_0 @x9)
                                                    (BoxInt_proj_0
                                                     (Prims.op_Subtraction
                                                      (FStar.List.Tot.Base.length
                                                       U_zero
                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                       (Prims.Cons
                                                        U_zero
                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                        @x2
                                                        @x3))
                                                      (BoxInt 1))))))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                 (forall ((@x12 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x12
                                                      (FStar.Tactics.CanonCommSwaps.swap
                                                       (FStar.List.Tot.Base.length
                                                        U_zero
                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                        x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                                                     ;; def=Prims.fst(578,11-578,13); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                     (= @x9 @x12))
                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                    (forall ((@x13 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x13
                                                         (Prims.list
                                                          U_zero
                                                          (FStar.Tactics.CanonCommSwaps.swap
                                                           (FStar.List.Tot.Base.length
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            (Prims.Cons
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             @x2
                                                             @x3)))))
                                                        ;; def=FStar.List.Tot.Base.fst(124,12-124,13); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                        (=
                                                         (Prims.Cons
                                                          U_zero
                                                          (FStar.Tactics.CanonCommSwaps.swap
                                                           (FStar.List.Tot.Base.length
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            (Prims.Cons
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             @x2
                                                             @x3)))
                                                          @x9
                                                          (Prims.Nil
                                                           U_zero
                                                           (FStar.Tactics.CanonCommSwaps.swap
                                                            (FStar.List.Tot.Base.length
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             (Prims.Cons
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              @x2
                                                              @x3)))))
                                                         @x13))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                       (forall ((@x14 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x14
                                                            (Prims.list
                                                             U_zero
                                                             (FStar.Tactics.CanonCommSwaps.swap
                                                              (FStar.List.Tot.Base.length
                                                               U_zero
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                               (Prims.Cons
                                                                U_zero
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                @x2
                                                                @x3)))))
                                                           ;; def=FStar.Tactics.CanonCommSwaps.fst(90,59-110,17); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                           (=
                                                            (FStar.List.Tot.Base.op_At
                                                             U_zero
                                                             (FStar.Tactics.CanonCommSwaps.swap
                                                              (FStar.List.Tot.Base.length
                                                               U_zero
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                               (Prims.Cons
                                                                U_zero
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                @x2
                                                                @x3)))
                                                             @x8
                                                             (Prims.Cons
                                                              U_zero
                                                              (FStar.Tactics.CanonCommSwaps.swap
                                                               (FStar.List.Tot.Base.length
                                                                U_zero
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                (Prims.Cons
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 @x2
                                                                 @x3)))
                                                              @x9
                                                              (Prims.Nil
                                                               U_zero
                                                               (FStar.Tactics.CanonCommSwaps.swap
                                                                (FStar.List.Tot.Base.length
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 (Prims.Cons
                                                                  U_zero
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  @x2
                                                                  @x3))))))
                                                            @x14))
                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                          (and
                                                           ;; def=FStar.Tactics.CanonCommSwaps.fst(110,8-110,17); use=FStar.Tactics.CanonCommSwaps.fst(110,8-110,17)
                                                           (forall ((@x15 Term))
                                                            (! (implies
                                                              (HasType @x15 Prims.nat)
                                                              ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,8-110,17)
                                                              (or
                                                               label_12
                                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,8-110,17)
                                                               (iff
                                                                ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,8-110,17)
                                                                (<
                                                                 (BoxInt_proj_0 @x15)
                                                                 (BoxInt_proj_0
                                                                  (Prims.op_Subtraction
                                                                   (FStar.List.Tot.Base.length
                                                                    U_zero
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    (Prims.Cons
                                                                     U_zero
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                     @x2
                                                                     @x3))
                                                                   (BoxInt 1))))
                                                                ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(110,8-110,17)
                                                                (<
                                                                 (BoxInt_proj_0 @x15)
                                                                 (BoxInt_proj_0
                                                                  (Prims.op_Subtraction
                                                                   (FStar.List.Tot.Base.length
                                                                    U_zero
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    x_b7e5de572d8603e64ece0cd9fa03750b_2)
                                                                   (BoxInt 1)))))))
                                                             :qid @query.24))
                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                           (forall ((@x15 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x15
                                                                (Prims.list
                                                                 U_zero
                                                                 (FStar.Tactics.CanonCommSwaps.swap
                                                                  (FStar.List.Tot.Base.length
                                                                   U_zero
                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                               (=
                                                                @x15
                                                                (FStar.List.Tot.Base.op_At
                                                                 U_zero
                                                                 (FStar.Tactics.CanonCommSwaps.swap
                                                                  (FStar.List.Tot.Base.length
                                                                   U_zero
                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                   (Prims.Cons
                                                                    U_zero
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    @x2
                                                                    @x3)))
                                                                 @x8
                                                                 (Prims.Cons
                                                                  U_zero
                                                                  (FStar.Tactics.CanonCommSwaps.swap
                                                                   (FStar.List.Tot.Base.length
                                                                    U_zero
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    (Prims.Cons
                                                                     U_zero
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                     @x2
                                                                     @x3)))
                                                                  @x9
                                                                  (Prims.Nil
                                                                   U_zero
                                                                   (FStar.Tactics.CanonCommSwaps.swap
                                                                    (FStar.List.Tot.Base.length
                                                                     U_zero
                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                     (Prims.Cons
                                                                      U_zero
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                      @x2
                                                                      @x3))))))))
                                                              ;; def=Prims.fst(322,46-322,58); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                              (Valid
                                                               ;; def=Prims.fst(322,46-322,58); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
                                                               (ApplyTT @x4 @x15)))
                                                             :qid @query.25))))
                                                         :qid @query.23)))
                                                      :qid @query.22)))
                                                   :qid @query.21))))
                                               :qid @query.20)))
                                            :qid @query.19))))
                                        :qid @query.17))))
                                    :qid @query.16)))
                                 :qid @query.15))))
                             :qid @query.14))))
                         :qid @query.13)))))
                    :qid @query.10)))
                 :qid @query.9)))
              :qid @query.8)))))
         :qid @query.4)))
      :qid @query.2))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Prims.list
           U_zero
           (FStar.Tactics.CanonCommSwaps.swap
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (>=
         (BoxInt_proj_0
          (FStar.List.Tot.Base.count
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_157b99e815dc43d99415725267e9c452_1
           x_b7e5de572d8603e64ece0cd9fa03750b_2))
         (BoxInt_proj_0 (BoxInt 1)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or
             label_13
             (HasType
              @x1
              (Prims.list
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (or
             label_14
             ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (Valid
              ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
              (FStar.Tactics.CanonCommSwaps.equal_counts
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                @x1))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (or
             label_15
             ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                @x1))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (or
             label_16
             ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (=
              (FStar.List.Tot.Base.hd
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (FStar.Tactics.CanonCommSwaps.apply_swaps
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                @x1))
              x_157b99e815dc43d99415725267e9c452_1)))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (ApplyTT @x0 @x1)))
          :qid @query.27)))
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
       (and
        ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (or
         label_17
         ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
         (>=
          (BoxInt_proj_0
           (FStar.List.Tot.Base.count
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_157b99e815dc43d99415725267e9c452_1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))
          (BoxInt_proj_0 (BoxInt 1))))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType
             @x1
             (Prims.list
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (Valid
             ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
             (FStar.Tactics.CanonCommSwaps.equal_counts
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_b7e5de572d8603e64ece0cd9fa03750b_2
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2
               @x1)))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (BoxBool_proj_0
             (Prims.uu___is_Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2
               @x1)))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (=
             (FStar.List.Tot.Base.hd
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2
               @x1))
             x_157b99e815dc43d99415725267e9c452_1)
            ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
            (=
             @x1
             (let ((@lb2 x_b7e5de572d8603e64ece0cd9fa03750b_2))
              (ite
               (is-Prims.Nil @lb2)
               (Prims.Nil
                U_zero
                (FStar.Tactics.CanonCommSwaps.swap
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_2)))
               (ite
                (is-Prims.Cons @lb2)
                (let
                  ((@lb3
                    (Prims.op_Equality
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (Prims.Cons_@hd @lb2)
                     x_157b99e815dc43d99415725267e9c452_1)))
                 (ite
                  (= @lb3 (BoxBool true))
                  (Prims.Nil
                   U_zero
                   (FStar.Tactics.CanonCommSwaps.swap
                    (FStar.List.Tot.Base.length
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                  (FStar.List.Tot.Base.op_At
                   U_zero
                   (FStar.Tactics.CanonCommSwaps.swap
                    (FStar.List.Tot.Base.length
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (Prims.Cons
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (Prims.Cons_@hd @lb2)
                      (Prims.Cons_@tl @lb2))))
                   (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    (Prims.Cons_@hd @lb2)
                    (Prims.Cons_@tl @lb2)
                    (FStar.Tactics.CanonCommSwaps.swap_to_front
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_157b99e815dc43d99415725267e9c452_1
                     (Prims.Cons_@tl @lb2)))
                   (Prims.Cons
                    U_zero
                    (FStar.Tactics.CanonCommSwaps.swap
                     (FStar.List.Tot.Base.length
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (Prims.Cons
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       (Prims.Cons_@hd @lb2)
                       (Prims.Cons_@tl @lb2))))
                    (BoxInt 0)
                    (Prims.Nil
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       (Prims.Cons
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        (Prims.Cons_@hd @lb2)
                        (Prims.Cons_@tl @lb2)))))))))
                Tm_unit)))))
           ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (Prims.list
                 U_zero
                 (FStar.Tactics.CanonCommSwaps.swap
                  (FStar.List.Tot.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))
               ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
               (= @x2 @x1))
              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
              (Valid
               ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
               (ApplyTT @x0 @x2)))
             :qid @query.29)))
          :qid @query.28))))
      :qid @query.26))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.swap_to_front, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_90b5932918e5b30de85a0cac19f72709 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_90b5932918e5b30de85a0cac19f72709))
  :named refinement_kinding_Tm_refine_90b5932918e5b30de85a0cac19f72709))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
      (or
       ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
       (Valid
        ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
        (Prims.precedes (U_succ U_zero) (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x3))
       ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
       (and
        ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25); use=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25)
        (Valid
         ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25); use=FStar.Tactics.CanonCommSwaps.fst(90,24-90,25)
         (Prims.op_Equals_Equals_Equals (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x3))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5)
        (or
         ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
         (Valid
          ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
          (Prims.precedes U_zero U_zero @x2 @x3 @x4 @x5))
         ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,35-112,5)
         (and
          ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36); use=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36); use=FStar.Tactics.CanonCommSwaps.fst(90,35-90,36)
           (Prims.op_Equals_Equals_Equals U_zero @x2 @x3 @x4 @x5))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5); use=FStar.Tactics.CanonCommSwaps.fst(99,2-112,5)
           (Prims.precedes U_zero U_zero (Prims.list U_zero @x2) (Prims.list U_zero @x3) @x1 @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_90b5932918e5b30de85a0cac19f72709))
  :named refinement_interpretation_Tm_refine_90b5932918e5b30de85a0cac19f72709))
; haseq for Tm_refine_90b5932918e5b30de85a0cac19f72709
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_90b5932918e5b30de85a0cac19f72709))
  :named haseqTm_refine_90b5932918e5b30de85a0cac19f72709))
(declare-fun Tm_refine_ae67f7a57fae477ff65786e6c19dac01 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ae67f7a57fae477ff65786e6c19dac01))
  :named refinement_kinding_Tm_refine_ae67f7a57fae477ff65786e6c19dac01))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x4))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(90,54-90,58)
      (>= (BoxInt_proj_0 (FStar.List.Tot.Base.count @x2 @x3 @x4)) (BoxInt_proj_0 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ae67f7a57fae477ff65786e6c19dac01))
  :named refinement_interpretation_Tm_refine_ae67f7a57fae477ff65786e6c19dac01))
; haseq for Tm_refine_ae67f7a57fae477ff65786e6c19dac01
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Tactics.CanonCommSwaps.fst(90,24-112,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x2))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x0 @x1 @x2))))
    :qid haseqTm_refine_ae67f7a57fae477ff65786e6c19dac01))
  :named haseqTm_refine_ae67f7a57fae477ff65786e6c19dac01))
; Encoding query formula : forall (a: Prims.eqtype)
;   (h: a)
;   (xs: Prims.list a)
;   (a: Prims.eqtype)
;   (h: a)
;   (xs: Prims.list a {a << a \/ a === a /\ (h << h \/ h === h /\ xs << xs)})
;   (ss:
;   _:
;   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;     {FStar.List.Tot.Base.count h xs >= 1}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.list a).
;     FStar.List.Tot.Base.length pure_result == FStar.List.Tot.Base.length xs ==>
;     FStar.Tactics.CanonCommSwaps.apply_swaps xs ss == pure_result ==>
;     FStar.Tactics.CanonCommSwaps.equal_counts xs pure_result /\ Cons? pure_result ==>
;     Cons? pure_result
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec swap_to_front’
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
   ;; def=FStar.Tactics.CanonCommSwaps.fst(90,0-112,5); use=FStar.Tactics.CanonCommSwaps.fst(90,0-112,5)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (Prims.list U_zero @x0))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 @x3)
       (HasType @x5 (Tm_refine_90b5932918e5b30de85a0cac19f72709 @x3 @x0 @x4 @x1 @x2))
       (HasType @x6 (Tm_refine_ae67f7a57fae477ff65786e6c19dac01 @x3 @x4 @x5)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(93,13-93,24)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.list U_zero @x3))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(93,13-93,24)
          (= (FStar.List.Tot.Base.length U_zero @x3 @x7) (FStar.List.Tot.Base.length U_zero @x3 @x5))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(93,8-93,30); use=FStar.Tactics.CanonCommSwaps.fst(93,8-93,30)
          (= (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x3 @x5 @x6) @x7)
          ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22)
           (FStar.Tactics.CanonCommSwaps.equal_counts @x3 @x5 @x7))
          ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12)
          (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x3 @x7)))
         ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.Tactics.CanonCommSwaps.fst(96,7-96,9)
         (or
          label_1
          ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.Tactics.CanonCommSwaps.fst(96,7-96,9)
          (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x3 @x7))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.swap_to_front, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun FStar.Tactics.CanonCommSwaps.swap_to_front (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2)
     (FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern
     ((FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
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
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonCommSwaps.swap_to_front
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 @x1)
      (HasType @x3 (Prims.list U_zero @x1))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27)
      (>= (BoxInt_proj_0 (FStar.List.Tot.Base.count @x1 @x2 @x3)) (BoxInt_proj_0 (BoxInt 1))))
     (=
      (FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (Prims.Nil
         U_zero
         (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x1 @x3)))
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb4) @x2)))
          (ite
           (= @lb5 (BoxBool true))
           (Prims.Nil
            U_zero
            (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x1 @x3)))
           (FStar.List.Tot.Base.op_At
            U_zero
            (FStar.Tactics.CanonCommSwaps.swap
             (FStar.List.Tot.Base.length
              U_zero
              @x1
              (Prims.Cons U_zero @x1 (Prims.Cons_@hd @lb4) (Prims.Cons_@tl @lb4))))
            (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
             @x1
             (Prims.Cons_@hd @lb4)
             (Prims.Cons_@tl @lb4)
             (FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented
              @u0
              @x1
              @x2
              (Prims.Cons_@tl @lb4)))
            (Prims.Cons
             U_zero
             (FStar.Tactics.CanonCommSwaps.swap
              (FStar.List.Tot.Base.length
               U_zero
               @x1
               (Prims.Cons U_zero @x1 (Prims.Cons_@hd @lb4) (Prims.Cons_@tl @lb4))))
             (BoxInt 0)
             (Prims.Nil
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                @x1
                (Prims.Cons U_zero @x1 (Prims.Cons_@hd @lb4) (Prims.Cons_@tl @lb4)))))))))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
; haseq for Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(90,60-90,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x0 @x1))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2))))
    :qid haseqTm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
  :named haseqTm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(90,60-90,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x2 @x3))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22)
       (FStar.Tactics.CanonCommSwaps.equal_counts
        @x2
        @x3
        (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x3 @x1)))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x3 @x1)))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14)
      (=
       (FStar.List.Tot.Base.hd
        U_zero
        @x2
        (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x2 @x3 @x1))
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
  :named refinement_interpretation_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(90,60-90,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
  :named refinement_kinding_Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 @x1)
      (HasType @x3 (Prims.list U_zero @x1))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27)
      (>= (BoxInt_proj_0 (FStar.List.Tot.Base.count @x1 @x2 @x3)) (BoxInt_proj_0 (BoxInt 1))))
     (HasType
      (FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x1 @x3 @x2)))
    :pattern ((FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.swap_to_front.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.CanonCommSwaps.swap_to_front; Namespace FStar.Tactics.CanonCommSwaps
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21); use=FStar.Tactics.CanonCommSwaps.fst(90,8-90,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27)
      (>= (BoxInt_proj_0 (FStar.List.Tot.Base.count @x0 @x1 @x2)) (BoxInt_proj_0 (BoxInt 1)))
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType
      (FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2)
      (Tm_refine_5c4d6f8532c0a2ef2c801b8660073f54 @x0 @x2 @x1)))
    :pattern ((FStar.Tactics.CanonCommSwaps.swap_to_front @x0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonCommSwaps.swap_to_front))
  :named typing_FStar.Tactics.CanonCommSwaps.swap_to_front))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; ys : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_953f4d307302ff9e8de03f493f13efd6 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,51-143,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_953f4d307302ff9e8de03f493f13efd6))
  :named refinement_kinding_Tm_refine_953f4d307302ff9e8de03f493f13efd6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,51-143,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero @x2)
        (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
        @x1
        x_b7e5de572d8603e64ece0cd9fa03750b_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x2)))
    :qid refinement_interpretation_Tm_refine_953f4d307302ff9e8de03f493f13efd6))
  :named refinement_interpretation_Tm_refine_953f4d307302ff9e8de03f493f13efd6))
; haseq for Tm_refine_953f4d307302ff9e8de03f493f13efd6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,51-143,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x0))))
    :qid haseqTm_refine_953f4d307302ff9e8de03f493f13efd6))
  :named haseqTm_refine_953f4d307302ff9e8de03f493f13efd6))
(declare-fun FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps (Term Term Term) Term)

(declare-fun Tm_refine_c577948d069e592ac87d23a979276e86 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(114,70-114,79)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c577948d069e592ac87d23a979276e86 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c577948d069e592ac87d23a979276e86 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c577948d069e592ac87d23a979276e86))
  :named refinement_kinding_Tm_refine_c577948d069e592ac87d23a979276e86))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(114,70-114,79)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c577948d069e592ac87d23a979276e86 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x3 @x4))))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45)
      (= @x2 (FStar.Tactics.CanonCommSwaps.apply_swaps U_zero @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c577948d069e592ac87d23a979276e86 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c577948d069e592ac87d23a979276e86))
  :named refinement_interpretation_Tm_refine_c577948d069e592ac87d23a979276e86))
; haseq for Tm_refine_c577948d069e592ac87d23a979276e86
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-56,65); use=FStar.Tactics.CanonCommSwaps.fst(114,70-114,79)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c577948d069e592ac87d23a979276e86 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.list
        U_zero
        (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length U_zero @x1 @x2))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c577948d069e592ac87d23a979276e86 @x0 @x1 @x2))))
    :qid haseqTm_refine_c577948d069e592ac87d23a979276e86))
  :named haseqTm_refine_c577948d069e592ac87d23a979276e86))
; xs: list a -> ys: list a {ys << ys} -> Pure (list (swap (length xs)))
(declare-fun Tm_arrow_d45194a21263d8a2538921758da0347d () Term)
; kinding_Tm_arrow_d45194a21263d8a2538921758da0347d
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d45194a21263d8a2538921758da0347d (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_d45194a21263d8a2538921758da0347d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,39-143,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d45194a21263d8a2538921758da0347d)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d45194a21263d8a2538921758da0347d))
    :qid FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_d45194a21263d8a2538921758da0347d))
  :named FStar.Tactics.CanonCommSwaps_pre_typing_Tm_arrow_d45194a21263d8a2538921758da0347d))
; interpretation_Tm_arrow_d45194a21263d8a2538921758da0347d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,39-143,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d45194a21263d8a2538921758da0347d)
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,39-143,5)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30)
          (Valid
           ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30)
           (FStar.Tactics.CanonCommSwaps.equal_counts @x1 @x2 @x3))
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Prims.list U_zero @x1))
          (HasType @x3 (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_c577948d069e592ac87d23a979276e86 @x3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_d45194a21263d8a2538921758da0347d.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,39-143,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_d45194a21263d8a2538921758da0347d.2))
      ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(114,39-143,5)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_d45194a21263d8a2538921758da0347d.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_d45194a21263d8a2538921758da0347d))
    :qid FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_d45194a21263d8a2538921758da0347d))
  :named FStar.Tactics.CanonCommSwaps_interpretation_Tm_arrow_d45194a21263d8a2538921758da0347d))
(declare-fun FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34); use=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps@tok @x0) @x1)
      @x2)
     (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps @x0 @x1 @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps@tok @x0) @x1)
       @x2))
    :qid token_correspondence_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps))
  :named token_correspondence_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34); use=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps@tok
       Tm_arrow_d45194a21263d8a2538921758da0347d))
     ;; def=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34); use=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT
         (ApplyTT (ApplyTT FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps@tok @x1) @x2)
         @x3)
        (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps @x1 @x2 @x3))
       :pattern ((FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps @x1 @x2 @x3))
       :qid function_token_typing_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps.1)))
    :pattern ((ApplyTT @x0 FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps@tok))
    :qid function_token_typing_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps))
  :named function_token_typing_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34); use=FStar.Tactics.CanonCommSwaps.fst(114,8-114,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30)
      (Valid
       ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30)
       (FStar.Tactics.CanonCommSwaps.equal_counts @x0 @x1 @x2))
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Tm_refine_953f4d307302ff9e8de03f493f13efd6 @x0)))
     (HasType
      (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps @x0 @x1 @x2)
      (Tm_refine_c577948d069e592ac87d23a979276e86 @x2 @x0 @x1)))
    :pattern ((FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps @x0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps))
  :named typing_FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps))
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
; Encoding query formula : (forall (p:
;     Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))))
;   .
;     FStar.Tactics.CanonCommSwaps.equal_counts xs ys /\
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;         ys == FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result ==> p pure_result) ==>
;     (forall (k:
;         Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs
;                     )))).
;         (forall (x: Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;             {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match ys with
;                 | [] ->
;                   (match xs with
;                     | [] -> []
;                     | _ :: _ -> [])
;                   <:
;                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;                 | y :: yt ->
;                   FStar.Tactics.CanonCommSwaps.swap_to_front y xs @
;                   FStar.Tactics.CanonCommSwaps.lift_swaps_cons y
;                     (FStar.List.Tot.Base.tl (FStar.Tactics.CanonCommSwaps.apply_swaps xs
;                             (FStar.Tactics.CanonCommSwaps.swap_to_front y xs)))
;                     (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps (FStar.List.Tot.Base.tl
;                             (FStar.Tactics.CanonCommSwaps.apply_swaps xs
;                                 (FStar.Tactics.CanonCommSwaps.swap_to_front y xs)))
;                         yt)) ==>
;               (forall (return_val:
;                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;                   return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (~(Nil? ys) /\ ~(Cons? ys) ==> Prims.l_False) /\
;         (ys == [] ==>
;           (forall (k:
;               Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                             xs)))).
;               (forall (x:
;                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;                   {:pattern Prims.guard_free (k x)}
;                   k x ==> k x) ==>
;               (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;               (xs == [] ==>
;                 (forall (any_result:
;                     Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;                     k any_result)) /\
;               (~(Nil? xs) ==>
;                 (forall (b: a) (b: Prims.list a).
;                     xs == b :: b ==>
;                     FStar.List.Tot.Base.count b xs >= 1 /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.List.Tot.Base.count b xs >= 1 ==>
;                         (forall (any_result:
;                             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                       xs))).
;                             k any_result)))))) /\
;         (~(Nil? ys) ==>
;           (forall (b: a) (b: Prims.list a).
;               ys == b :: b ==>
;               FStar.List.Tot.Base.count b ys >= 1 /\
;               (forall (pure_result: Prims.unit).
;                   FStar.List.Tot.Base.count b ys >= 1 ==>
;                   FStar.List.Tot.Base.count b xs >= 1 /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.count b xs >= 1 ==>
;                       FStar.List.Tot.Base.count b xs >= 1 /\
;                       (forall (pure_result:
;                           Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs
;                                   ))).
;                           FStar.Tactics.CanonCommSwaps.equal_counts xs
;                             (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;                           Cons? (FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result) /\
;                           FStar.List.Tot.Base.hd (FStar.Tactics.CanonCommSwaps.apply_swaps xs
;                                 pure_result) ==
;                           b ==>
;                           FStar.Tactics.CanonCommSwaps.swap_to_front b xs == pure_result ==>
;                           (forall (pure_result: Prims.list a).
;                               FStar.List.Tot.Base.length pure_result ==
;                               FStar.List.Tot.Base.length xs ==>
;                               FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result == pure_result ==>
;                               Cons? pure_result /\
;                               (forall (any_result: Prims.list a).
;                                   pure_result == any_result ==>
;                                   (forall (any_result: Prims.list a).
;                                       FStar.List.Tot.Base.tl pure_result == any_result ==>
;                                       FStar.Tactics.CanonCommSwaps.equal_counts (b :: any_result)
;                                         (b :: b) /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.Tactics.CanonCommSwaps.equal_counts any_result b ==>
;                                           b << ys /\
;                                           (forall (any_result: Prims.list a).
;                                               b == any_result ==>
;                                               FStar.Tactics.CanonCommSwaps.equal_counts any_result b /\
;                                               (forall (pure_result:
;                                                   Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length
;                                                             any_result))).
;                                                   b ==
;                                                   FStar.Tactics.CanonCommSwaps.apply_swaps any_result
;                                                     pure_result ==>
;                                                   FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps
;                                                     any_result
;                                                     b ==
;                                                   pure_result ==>
;                                                   (forall (pure_result:
;                                                       Prims.list (FStar.Tactics.CanonCommSwaps.swap (
;                                                               FStar.List.Tot.Base.length (b ::
;                                                                   any_result)))).
;                                                       FStar.Tactics.CanonCommSwaps.apply_swaps (b ::
;                                                           any_result)
;                                                         pure_result ==
;                                                       b ::
;                                                       FStar.Tactics.CanonCommSwaps.apply_swaps any_result
;                                                         pure_result ==>
;                                                       FStar.Tactics.CanonCommSwaps.lift_swaps_cons b
;                                                         any_result
;                                                         pure_result ==
;                                                       pure_result ==>
;                                                       (forall (x: Prims.nat).
;                                                           x <
;                                                           FStar.List.Tot.Base.length (b ::
;                                                               any_result) -
;                                                           1 <==>
;                                                           x < FStar.List.Tot.Base.length xs - 1) /\
;                                                       (forall (any_result:
;                                                           Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                 (FStar.List.Tot.Base.length (b ::
;                                                                       any_result)))).
;                                                           pure_result == any_result ==>
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.Tactics.CanonCommSwaps.apply_swaps
;                                                                 xs
;                                                                 (pure_result @ pure_result) ==
;                                                               FStar.Tactics.CanonCommSwaps.apply_swaps
;                                                                 (FStar.Tactics.CanonCommSwaps.apply_swaps
;                                                                     xs
;                                                                     pure_result)
;                                                                 pure_result ==>
;                                                               (forall (x: Prims.nat).
;                                                                   x <
;                                                                   FStar.List.Tot.Base.length (b ::
;                                                                       any_result) -
;                                                                   1 <==>
;                                                                   x <
;                                                                   FStar.List.Tot.Base.length xs - 1) /\
;                                                               (forall (any_result:
;                                                                   Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                         (FStar.List.Tot.Base.length (
;                                                                               b :: any_result)))).
;                                                                   pure_result == any_result ==>
;                                                                   (forall (any_result:
;                                                                       Prims.list (FStar.Tactics.CanonCommSwaps.swap
;                                                                             (FStar.List.Tot.Base.length
;                                                                                 xs))).
;                                                                       k any_result)))))))))))))))))) /\
; (forall (p:
;     Prims.pure_post (Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))))
;   .
;     FStar.Tactics.CanonCommSwaps.equal_counts xs ys /\
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;         ys == FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result ==> p pure_result) ==>
;     FStar.Tactics.CanonCommSwaps.equal_counts xs ys /\
;     (forall (pure_result:
;         Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;         ys == FStar.Tactics.CanonCommSwaps.apply_swaps xs pure_result ==>
;         pure_result ==
;         (match ys with
;           | [] ->
;             (match xs with
;               | [] -> []
;               | _ :: _ -> [])
;             <:
;             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))
;           | y :: yt ->
;             FStar.Tactics.CanonCommSwaps.swap_to_front y xs @
;             FStar.Tactics.CanonCommSwaps.lift_swaps_cons y
;               (FStar.List.Tot.Base.tl (FStar.Tactics.CanonCommSwaps.apply_swaps xs
;                       (FStar.Tactics.CanonCommSwaps.swap_to_front y xs)))
;               (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps (FStar.List.Tot.Base.tl (FStar.Tactics.CanonCommSwaps.apply_swaps
;                           xs
;                           (FStar.Tactics.CanonCommSwaps.swap_to_front y xs)))
;                   yt)) ==>
;         (forall (return_val:
;             Prims.list (FStar.Tactics.CanonCommSwaps.swap (FStar.List.Tot.Base.length xs))).
;             return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec equal_counts_implies_swaps’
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
    ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Prims.list
           U_zero
           (FStar.Tactics.CanonCommSwaps.swap
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
        (Valid
         ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
         (FStar.Tactics.CanonCommSwaps.equal_counts
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_b7e5de572d8603e64ece0cd9fa03750b_1
          x_b7e5de572d8603e64ece0cd9fa03750b_2))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or
             label_1
             (HasType
              @x1
              (Prims.list
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (or
             label_2
             ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
             (=
              x_b7e5de572d8603e64ece0cd9fa03750b_2
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1
               @x1))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
             (ApplyTT @x0 @x1)))
          :qid @query.1)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.pure_post
             U_zero
             (Prims.list
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
           ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
           (forall ((@x2 Term))
            (! (implies
              (implies
               ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
               (=
                @x2
                (let ((@lb3 x_b7e5de572d8603e64ece0cd9fa03750b_2))
                 (ite
                  (is-Prims.Nil @lb3)
                  (let ((@lb4 x_b7e5de572d8603e64ece0cd9fa03750b_1))
                   (ite
                    (is-Prims.Nil @lb4)
                    (Prims.Nil
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                    (ite
                     (is-Prims.Cons @lb4)
                     (Prims.Nil
                      U_zero
                      (FStar.Tactics.CanonCommSwaps.swap
                       (FStar.List.Tot.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                     Tm_unit)))
                  (ite
                   (is-Prims.Cons @lb3)
                   (FStar.List.Tot.Base.op_At
                    U_zero
                    (FStar.Tactics.CanonCommSwaps.swap
                     (FStar.List.Tot.Base.length
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_b7e5de572d8603e64ece0cd9fa03750b_1))
                    (FStar.Tactics.CanonCommSwaps.swap_to_front
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (Prims.Cons_@hd @lb3)
                     x_b7e5de572d8603e64ece0cd9fa03750b_1)
                    (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (Prims.Cons_@hd @lb3)
                     (FStar.List.Tot.Base.tl
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (FStar.Tactics.CanonCommSwaps.apply_swaps
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_1
                       (FStar.Tactics.CanonCommSwaps.swap_to_front
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        (Prims.Cons_@hd @lb3)
                        x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                     (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (FStar.List.Tot.Base.tl
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       (FStar.Tactics.CanonCommSwaps.apply_swaps
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b7e5de572d8603e64ece0cd9fa03750b_1
                        (FStar.Tactics.CanonCommSwaps.swap_to_front
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         (Prims.Cons_@hd @lb3)
                         x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                      (Prims.Cons_@tl @lb3))))
                   Tm_unit))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.list
                     U_zero
                     (FStar.Tactics.CanonCommSwaps.swap
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x3 @x2))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x0 @x3)))
                 :qid @query.4)))
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
          (and
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-114,53); use=FStar.Tactics.CanonCommSwaps.fst(119,8-119,10)
            (and
             ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-114,53); use=FStar.Tactics.CanonCommSwaps.fst(119,8-119,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-114,53); use=FStar.Tactics.CanonCommSwaps.fst(119,8-119,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2)))
             ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-114,53); use=FStar.Tactics.CanonCommSwaps.fst(119,8-119,10)
             (not
              ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-114,53); use=FStar.Tactics.CanonCommSwaps.fst(119,8-119,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2))))
            label_3)
           (implies
            ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-120,6); use=FStar.Tactics.CanonCommSwaps.fst(119,8-120,6)
            (=
             x_b7e5de572d8603e64ece0cd9fa03750b_2
             (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
            ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (Prims.pure_post
                  U_zero
                  (Prims.list
                   U_zero
                   (FStar.Tactics.CanonCommSwaps.swap
                    (FStar.List.Tot.Base.length
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                (forall ((@x3 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                   (Valid
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                    (ApplyTT @x1 @x3))
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                    (ApplyTT @x2 @x3)))
                  :weight 0
                  :pattern ((ApplyTT @x2 @x3))
                  :qid @query.6)))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
               (and
                (implies
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-114,50); use=FStar.Tactics.CanonCommSwaps.fst(122,12-122,14)
                 (and
                  ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-114,50); use=FStar.Tactics.CanonCommSwaps.fst(122,12-122,14)
                  (not
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-114,50); use=FStar.Tactics.CanonCommSwaps.fst(122,12-122,14)
                   (BoxBool_proj_0
                    (Prims.uu___is_Nil
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                  ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-114,50); use=FStar.Tactics.CanonCommSwaps.fst(122,12-122,14)
                  (not
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-114,50); use=FStar.Tactics.CanonCommSwaps.fst(122,12-122,14)
                   (BoxBool_proj_0
                    (Prims.uu___is_Cons
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                 label_4)
                (implies
                 ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-123,10); use=FStar.Tactics.CanonCommSwaps.fst(122,12-123,10)
                 (=
                  x_b7e5de572d8603e64ece0cd9fa03750b_1
                  (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                 (forall ((@x3 Term))
                  (! (implies
                    (HasType
                     @x3
                     (Prims.list
                      U_zero
                      (FStar.Tactics.CanonCommSwaps.swap
                       (FStar.List.Tot.Base.length
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                     (ApplyTT @x2 @x3)))
                   :qid @query.7)))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                 (not
                  ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-114,50); use=FStar.Tactics.CanonCommSwaps.fst(122,12-122,14)
                  (BoxBool_proj_0
                   (Prims.uu___is_Nil
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                 (forall ((@x3 Term))
                  (! (implies
                    (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(114,48-124,13); use=FStar.Tactics.CanonCommSwaps.fst(122,12-124,13)
                        (=
                         x_b7e5de572d8603e64ece0cd9fa03750b_1
                         (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x4)))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(126,10-126,16)
                       (and
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(126,17-126,34); use=FStar.Tactics.CanonCommSwaps.fst(126,10-126,16)
                        (or
                         label_5
                         ;; def=FStar.Tactics.CanonCommSwaps.fst(126,17-126,34); use=FStar.Tactics.CanonCommSwaps.fst(126,10-126,16)
                         (>=
                          (BoxInt_proj_0
                           (FStar.List.Tot.Base.count
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            @x3
                            x_b7e5de572d8603e64ece0cd9fa03750b_1))
                          (BoxInt_proj_0 (BoxInt 1))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(126,10-126,16)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Prims.unit)
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(126,17-126,34); use=FStar.Tactics.CanonCommSwaps.fst(126,10-126,16)
                            (>=
                             (BoxInt_proj_0
                              (FStar.List.Tot.Base.count
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x3
                               x_b7e5de572d8603e64ece0cd9fa03750b_1))
                             (BoxInt_proj_0 (BoxInt 1))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType
                               @x6
                               (Prims.list
                                U_zero
                                (FStar.Tactics.CanonCommSwaps.swap
                                 (FStar.List.Tot.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                              ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                              (Valid
                               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                               (ApplyTT @x2 @x6)))
                             :qid @query.11)))
                          :qid @query.10))))
                      :qid @query.9)))
                   :qid @query.8)))))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (not
             ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-114,53); use=FStar.Tactics.CanonCommSwaps.fst(119,8-119,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-130,9); use=FStar.Tactics.CanonCommSwaps.fst(119,8-130,9)
                   (=
                    x_b7e5de572d8603e64ece0cd9fa03750b_2
                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(132,6-132,12)
                  (and
                   ;; def=FStar.Tactics.CanonCommSwaps.fst(132,13-132,30); use=FStar.Tactics.CanonCommSwaps.fst(132,6-132,12)
                   (or
                    label_6
                    ;; def=FStar.Tactics.CanonCommSwaps.fst(132,13-132,30); use=FStar.Tactics.CanonCommSwaps.fst(132,6-132,12)
                    (>=
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.count
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       @x2
                       x_b7e5de572d8603e64ece0cd9fa03750b_2))
                     (BoxInt_proj_0 (BoxInt 1))))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(132,6-132,12)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.unit)
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(132,13-132,30); use=FStar.Tactics.CanonCommSwaps.fst(132,6-132,12)
                       (>=
                        (BoxInt_proj_0
                         (FStar.List.Tot.Base.count
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          @x2
                          x_b7e5de572d8603e64ece0cd9fa03750b_2))
                        (BoxInt_proj_0 (BoxInt 1))))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(133,6-133,12)
                      (and
                       ;; def=FStar.Tactics.CanonCommSwaps.fst(133,13-133,30); use=FStar.Tactics.CanonCommSwaps.fst(133,6-133,12)
                       (or
                        label_7
                        ;; def=FStar.Tactics.CanonCommSwaps.fst(133,13-133,30); use=FStar.Tactics.CanonCommSwaps.fst(133,6-133,12)
                        (>=
                         (BoxInt_proj_0
                          (FStar.List.Tot.Base.count
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           @x2
                           x_b7e5de572d8603e64ece0cd9fa03750b_1))
                         (BoxInt_proj_0 (BoxInt 1))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(133,6-133,12)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.unit)
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(133,13-133,30); use=FStar.Tactics.CanonCommSwaps.fst(133,6-133,12)
                           (>=
                            (BoxInt_proj_0
                             (FStar.List.Tot.Base.count
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              @x2
                              x_b7e5de572d8603e64ece0cd9fa03750b_1))
                            (BoxInt_proj_0 (BoxInt 1))))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                          (and
                           ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                           (or
                            label_8
                            ;; def=FStar.Tactics.CanonCommSwaps.fst(91,12-91,27); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                            (>=
                             (BoxInt_proj_0
                              (FStar.List.Tot.Base.count
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x2
                               x_b7e5de572d8603e64ece0cd9fa03750b_1))
                             (BoxInt_proj_0 (BoxInt 1))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType
                                @x6
                                (Prims.list
                                 U_zero
                                 (FStar.Tactics.CanonCommSwaps.swap
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                               (Valid
                                ;; def=FStar.Tactics.CanonCommSwaps.fst(94,4-94,22); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                                (FStar.Tactics.CanonCommSwaps.equal_counts
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 x_b7e5de572d8603e64ece0cd9fa03750b_1
                                 (FStar.Tactics.CanonCommSwaps.apply_swaps
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1
                                  @x6)))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(95,4-95,12); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                               (BoxBool_proj_0
                                (Prims.uu___is_Cons
                                 U_zero
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 (FStar.Tactics.CanonCommSwaps.apply_swaps
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1
                                  @x6)))
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(96,4-96,14); use=FStar.Tactics.CanonCommSwaps.fst(134,16-134,29)
                               (=
                                (FStar.List.Tot.Base.hd
                                 U_zero
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 (FStar.Tactics.CanonCommSwaps.apply_swaps
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1
                                  @x6))
                                @x2)
                               ;; def=FStar.Tactics.CanonCommSwaps.fst(134,10-134,34); use=FStar.Tactics.CanonCommSwaps.fst(134,10-134,34)
                               (=
                                (FStar.Tactics.CanonCommSwaps.swap_to_front
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x2
                                 x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                @x6))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(135,16-135,27)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(35,38-35,60); use=FStar.Tactics.CanonCommSwaps.fst(135,16-135,27)
                                  (=
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7)
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(135,10-135,34); use=FStar.Tactics.CanonCommSwaps.fst(135,10-135,34)
                                  (=
                                   (FStar.Tactics.CanonCommSwaps.apply_swaps
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b7e5de572d8603e64ece0cd9fa03750b_1
                                    @x6)
                                   @x7))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                 (and
                                  ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.Tactics.CanonCommSwaps.fst(136,18-136,21)
                                  (or
                                   label_9
                                   ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.Tactics.CanonCommSwaps.fst(136,18-136,21)
                                   (BoxBool_proj_0
                                    (Prims.uu___is_Cons
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7)))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x8
                                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                      ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                      (= @x7 @x8))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x9
                                          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                         ;; def=FStar.Tactics.CanonCommSwaps.fst(136,10-136,21); use=FStar.Tactics.CanonCommSwaps.fst(136,10-136,21)
                                         (=
                                          (FStar.List.Tot.Base.tl
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           @x7)
                                          @x9))
                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                        (and
                                         ;; def=FStar.Tactics.CanonCommSwaps.fst(50,12-50,40); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                         (or
                                          label_10
                                          ;; def=FStar.Tactics.CanonCommSwaps.fst(50,12-50,40); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                          (Valid
                                           ;; def=FStar.Tactics.CanonCommSwaps.fst(50,12-50,40); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                           (FStar.Tactics.CanonCommSwaps.equal_counts
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            (Prims.Cons
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             @x2
                                             @x9)
                                            (Prims.Cons
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             @x2
                                             @x3))))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 Prims.unit)
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(51,11-51,29); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                             (Valid
                                              ;; def=FStar.Tactics.CanonCommSwaps.fst(51,11-51,29); use=FStar.Tactics.CanonCommSwaps.fst(137,6-137,26)
                                              (FStar.Tactics.CanonCommSwaps.equal_counts
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               @x9
                                               @x3)))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                            (and
                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(138,46-138,48)
                                             (or
                                              label_11
                                              ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(138,46-138,48)
                                              (Valid
                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(138,46-138,48)
                                               (Prims.precedes
                                                U_zero
                                                U_zero
                                                (Prims.list
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                (Prims.list
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                @x3
                                                x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  (Prims.list
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(114,51-130,9); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                 (= @x3 @x11))
                                                ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(138,16-138,42)
                                                (and
                                                 ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(138,16-138,42)
                                                 (or
                                                  label_12
                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(138,16-138,42)
                                                  (Valid
                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(138,16-138,42)
                                                   (FStar.Tactics.CanonCommSwaps.equal_counts
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    @x9
                                                    @x3)))
                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(138,16-138,42)
                                                 (forall ((@x12 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x12
                                                      (Prims.list
                                                       U_zero
                                                       (FStar.Tactics.CanonCommSwaps.swap
                                                        (FStar.List.Tot.Base.length
                                                         U_zero
                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                         @x9))))
                                                     ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(138,16-138,42)
                                                     (=
                                                      @x3
                                                      (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                       U_zero
                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                       @x9
                                                       @x12))
                                                     ;; def=FStar.Tactics.CanonCommSwaps.fst(138,10-138,48); use=FStar.Tactics.CanonCommSwaps.fst(138,10-138,48)
                                                     (=
                                                      (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps
                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                       @x9
                                                       @x3)
                                                      @x12))
                                                    ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(139,17-139,32)
                                                    (forall ((@x13 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x13
                                                         (Prims.list
                                                          U_zero
                                                          (FStar.Tactics.CanonCommSwaps.swap
                                                           (FStar.List.Tot.Base.length
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            (Prims.Cons
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             @x2
                                                             @x9)))))
                                                        ;; def=FStar.Tactics.CanonCommSwaps.fst(78,4-78,53); use=FStar.Tactics.CanonCommSwaps.fst(139,17-139,32)
                                                        (=
                                                         (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                          U_zero
                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                          (Prims.Cons
                                                           U_zero
                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                           @x2
                                                           @x9)
                                                          @x13)
                                                         (Prims.Cons
                                                          U_zero
                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                          @x2
                                                          (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                           U_zero
                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                           @x9
                                                           @x12)))
                                                        ;; def=FStar.Tactics.CanonCommSwaps.fst(139,10-139,41); use=FStar.Tactics.CanonCommSwaps.fst(139,10-139,41)
                                                        (=
                                                         (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                          @x2
                                                          @x9
                                                          @x12)
                                                         @x13))
                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                       (and
                                                        ;; def=FStar.Tactics.CanonCommSwaps.fst(141,26-141,30); use=FStar.Tactics.CanonCommSwaps.fst(141,26-141,30)
                                                        (forall ((@x14 Term))
                                                         (! (implies
                                                           (HasType @x14 Prims.nat)
                                                           ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(141,26-141,30)
                                                           (or
                                                            label_13
                                                            ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(141,26-141,30)
                                                            (iff
                                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(141,26-141,30)
                                                             (<
                                                              (BoxInt_proj_0 @x14)
                                                              (BoxInt_proj_0
                                                               (Prims.op_Subtraction
                                                                (FStar.List.Tot.Base.length
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 (Prims.Cons
                                                                  U_zero
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  @x2
                                                                  @x9))
                                                                (BoxInt 1))))
                                                             ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(141,26-141,30)
                                                             (<
                                                              (BoxInt_proj_0 @x14)
                                                              (BoxInt_proj_0
                                                               (Prims.op_Subtraction
                                                                (FStar.List.Tot.Base.length
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                                                (BoxInt 1)))))))
                                                          :qid @query.24))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                        (forall ((@x14 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x14
                                                             (Prims.list
                                                              U_zero
                                                              (FStar.Tactics.CanonCommSwaps.swap
                                                               (FStar.List.Tot.Base.length
                                                                U_zero
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                (Prims.Cons
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 @x2
                                                                 @x9)))))
                                                            ;; def=FStar.Tactics.CanonCommSwaps.fst(58,50-139,14); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                            (= @x13 @x14))
                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(141,6-141,18)
                                                           (forall ((@x15 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x15 Prims.unit)
                                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(59,11-59,77); use=FStar.Tactics.CanonCommSwaps.fst(141,6-141,18)
                                                               (=
                                                                (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 x_b7e5de572d8603e64ece0cd9fa03750b_1
                                                                 (FStar.List.Tot.Base.op_At
                                                                  U_zero
                                                                  (FStar.Tactics.CanonCommSwaps.swap
                                                                   (FStar.List.Tot.Base.length
                                                                    U_zero
                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                    x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                                                  @x6
                                                                  @x13))
                                                                (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 (FStar.Tactics.CanonCommSwaps.apply_swaps
                                                                  U_zero
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  x_b7e5de572d8603e64ece0cd9fa03750b_1
                                                                  @x6)
                                                                 @x13)))
                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                              (and
                                                               ;; def=FStar.Tactics.CanonCommSwaps.fst(142,12-142,16); use=FStar.Tactics.CanonCommSwaps.fst(142,12-142,16)
                                                               (forall ((@x16 Term))
                                                                (! (implies
                                                                  (HasType @x16 Prims.nat)
                                                                  ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(142,12-142,16)
                                                                  (or
                                                                   label_14
                                                                   ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(142,12-142,16)
                                                                   (iff
                                                                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(142,12-142,16)
                                                                    (<
                                                                     (BoxInt_proj_0 @x16)
                                                                     (BoxInt_proj_0
                                                                      (Prims.op_Subtraction
                                                                       (FStar.List.Tot.Base.length
                                                                        U_zero
                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                        (Prims.Cons
                                                                         U_zero
                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                         @x2
                                                                         @x9))
                                                                       (BoxInt 1))))
                                                                    ;; def=FStar.Tactics.CanonCommSwaps.fst(20,31-20,38); use=FStar.Tactics.CanonCommSwaps.fst(142,12-142,16)
                                                                    (<
                                                                     (BoxInt_proj_0 @x16)
                                                                     (BoxInt_proj_0
                                                                      (Prims.op_Subtraction
                                                                       (FStar.List.Tot.Base.length
                                                                        U_zero
                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                        x_b7e5de572d8603e64ece0cd9fa03750b_1)
                                                                       (BoxInt 1)))))))
                                                                 :qid @query.27))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                               (forall ((@x16 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x16
                                                                    (Prims.list
                                                                     U_zero
                                                                     (FStar.Tactics.CanonCommSwaps.swap
                                                                      (FStar.List.Tot.Base.length
                                                                       U_zero
                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                       (Prims.Cons
                                                                        U_zero
                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                        @x2
                                                                        @x9)))))
                                                                   ;; def=FStar.List.Tot.Base.fst(124,12-124,13); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                                   (= @x13 @x16))
                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                                  (forall ((@x17 Term))
                                                                   (! (implies
                                                                     (HasType
                                                                      @x17
                                                                      (Prims.list
                                                                       U_zero
                                                                       (FStar.Tactics.CanonCommSwaps.swap
                                                                        (FStar.List.Tot.Base.length
                                                                         U_zero
                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                         x_b7e5de572d8603e64ece0cd9fa03750b_1))))
                                                                     ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                                     (Valid
                                                                      ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
                                                                      (ApplyTT @x1 @x17)))
                                                                    :qid @query.29)))
                                                                 :qid @query.28))))
                                                             :qid @query.26)))
                                                          :qid @query.25))))
                                                      :qid @query.23)))
                                                   :qid @query.22))))
                                               :qid @query.21))))
                                           :qid @query.20))))
                                       :qid @query.19)))
                                    :qid @query.18))))
                                :qid @query.17)))
                             :qid @query.16))))
                         :qid @query.15))))
                     :qid @query.14))))
                 :qid @query.13)))
              :qid @query.12)))))
         :qid @query.2)))
      :qid @query))
    ;; def=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Prims.list
           U_zero
           (FStar.Tactics.CanonCommSwaps.swap
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
        ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
        (Valid
         ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
         (FStar.Tactics.CanonCommSwaps.equal_counts
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_b7e5de572d8603e64ece0cd9fa03750b_1
          x_b7e5de572d8603e64ece0cd9fa03750b_2))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or
             label_15
             (HasType
              @x1
              (Prims.list
               U_zero
               (FStar.Tactics.CanonCommSwaps.swap
                (FStar.List.Tot.Base.length
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (or
             label_16
             ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
             (=
              x_b7e5de572d8603e64ece0cd9fa03750b_2
              (FStar.Tactics.CanonCommSwaps.apply_swaps
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1
               @x1))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
             (ApplyTT @x0 @x1)))
          :qid @query.31)))
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
       (and
        ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
        (or
         label_17
         ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
         (Valid
          ;; def=FStar.Tactics.CanonCommSwaps.fst(115,12-115,30); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
          (FStar.Tactics.CanonCommSwaps.equal_counts
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1
           x_b7e5de572d8603e64ece0cd9fa03750b_2)))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType
             @x1
             (Prims.list
              U_zero
              (FStar.Tactics.CanonCommSwaps.swap
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1))))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(116,22-116,45); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (=
             x_b7e5de572d8603e64ece0cd9fa03750b_2
             (FStar.Tactics.CanonCommSwaps.apply_swaps
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_b7e5de572d8603e64ece0cd9fa03750b_1
              @x1))
            ;; def=FStar.Tactics.CanonCommSwaps.fst(56,47-143,5); use=FStar.Tactics.CanonCommSwaps.fst(119,2-143,5)
            (=
             @x1
             (let ((@lb2 x_b7e5de572d8603e64ece0cd9fa03750b_2))
              (ite
               (is-Prims.Nil @lb2)
               (let ((@lb3 x_b7e5de572d8603e64ece0cd9fa03750b_1))
                (ite
                 (is-Prims.Nil @lb3)
                 (Prims.Nil
                  U_zero
                  (FStar.Tactics.CanonCommSwaps.swap
                   (FStar.List.Tot.Base.length
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                 (ite
                  (is-Prims.Cons @lb3)
                  (Prims.Nil
                   U_zero
                   (FStar.Tactics.CanonCommSwaps.swap
                    (FStar.List.Tot.Base.length
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                  Tm_unit)))
               (ite
                (is-Prims.Cons @lb2)
                (FStar.List.Tot.Base.op_At
                 U_zero
                 (FStar.Tactics.CanonCommSwaps.swap
                  (FStar.List.Tot.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_b7e5de572d8603e64ece0cd9fa03750b_1))
                 (FStar.Tactics.CanonCommSwaps.swap_to_front
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  (Prims.Cons_@hd @lb2)
                  x_b7e5de572d8603e64ece0cd9fa03750b_1)
                 (FStar.Tactics.CanonCommSwaps.lift_swaps_cons
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  (Prims.Cons_@hd @lb2)
                  (FStar.List.Tot.Base.tl
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   (FStar.Tactics.CanonCommSwaps.apply_swaps
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_b7e5de572d8603e64ece0cd9fa03750b_1
                    (FStar.Tactics.CanonCommSwaps.swap_to_front
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     (Prims.Cons_@hd @lb2)
                     x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                  (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   (FStar.List.Tot.Base.tl
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    (FStar.Tactics.CanonCommSwaps.apply_swaps
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_1
                     (FStar.Tactics.CanonCommSwaps.swap_to_front
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      (Prims.Cons_@hd @lb2)
                      x_b7e5de572d8603e64ece0cd9fa03750b_1)))
                   (Prims.Cons_@tl @lb2))))
                Tm_unit)))))
           ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (Prims.list
                 U_zero
                 (FStar.Tactics.CanonCommSwaps.swap
                  (FStar.List.Tot.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_b7e5de572d8603e64ece0cd9fa03750b_1))))
               ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
               (= @x2 @x1))
              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
              (Valid
               ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
               (ApplyTT @x0 @x2)))
             :qid @query.33)))
          :qid @query.32))))
      :qid @query.30))))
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

; QUERY ID: (FStar.Tactics.CanonCommSwaps.equal_counts_implies_swaps, 1)
; STATUS: unsat
