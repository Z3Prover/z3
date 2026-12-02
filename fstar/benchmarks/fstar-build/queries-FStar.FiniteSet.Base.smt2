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

(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.mem @x0 @x1 @x2)
     (FStar.List.Tot.Base.mem.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.mem
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxBool false)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb4) @x2)))
          (ite
           (= @lb5 (BoxBool true))
           (BoxBool true)
           (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.List.Tot.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.mem))
  :named typing_FStar.List.Tot.Base.mem))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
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
(declare-fun Tm_refine_dec52da308654e96a68ebbda1da2ce11 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
      ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
      (or
       ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
       (and
        ;; def=FStar.FiniteSet.Base.fsti(57,28-57,29); use=FStar.FiniteSet.Base.fsti(57,28-57,29)
        (Valid
         ;; def=FStar.FiniteSet.Base.fsti(57,28-57,29); use=FStar.FiniteSet.Base.fsti(57,28-57,29)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
        (Valid
         ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
         (Prims.precedes
          U_zero
          U_zero
          (Prims.list U_zero @x2)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1
          x_b7e5de572d8603e64ece0cd9fa03750b_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2)))
    :qid refinement_interpretation_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_interpretation_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; haseq for Tm_refine_dec52da308654e96a68ebbda1da2ce11
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0))))
    :qid haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)

; xs: list a {a << a \/ a === a /\ xs << xs} -> bool
(declare-fun Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf () Term)
; kinding_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
; interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf)
     (and
      ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf.1))
      (IsTotFun @x0)
      ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(57,28-60,59)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
(declare-fun FStar.FiniteSet.Base.list_nonrepeating@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT FStar.FiniteSet.Base.list_nonrepeating@tok @x0) @x1)
     (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.FiniteSet.Base.list_nonrepeating@tok @x0) @x1))
    :qid token_correspondence_FStar.FiniteSet.Base.list_nonrepeating))
  :named token_correspondence_FStar.FiniteSet.Base.list_nonrepeating))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.FiniteSet.Base.list_nonrepeating@tok Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
     ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT FStar.FiniteSet.Base.list_nonrepeating@tok @x1) @x2)
        (FStar.FiniteSet.Base.list_nonrepeating @x1 @x2))
       :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x1 @x2))
       :qid function_token_typing_FStar.FiniteSet.Base.list_nonrepeating.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.list_nonrepeating@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.list_nonrepeating))
  :named function_token_typing_FStar.FiniteSet.Base.list_nonrepeating))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.list_nonrepeating))
  :named typing_FStar.FiniteSet.Base.list_nonrepeating))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (~(Nil? xs) ==>
;     (forall (b: a) (b: Prims.list a).
;         xs == b :: b ==> Prims.op_Negation (FStar.List.Tot.Base.mem b b) ==> a << a \/ b << xs))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_nonrepeating’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
      (and
       (implies
        ;; def=FStar.FiniteSet.Base.fsti(57,40-57,42); use=FStar.FiniteSet.Base.fsti(58,8-58,10)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(57,40-57,42); use=FStar.FiniteSet.Base.fsti(58,8-58,10)
         (not
          ;; def=FStar.FiniteSet.Base.fsti(57,40-57,42); use=FStar.FiniteSet.Base.fsti(58,8-58,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.FiniteSet.Base.fsti(57,40-57,42); use=FStar.FiniteSet.Base.fsti(58,8-58,10)
         (not
          ;; def=FStar.FiniteSet.Base.fsti(57,40-57,42); use=FStar.FiniteSet.Base.fsti(58,8-58,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
        (not
         ;; def=FStar.FiniteSet.Base.fsti(57,40-57,42); use=FStar.FiniteSet.Base.fsti(58,8-58,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fsti(58,2-60,59)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.FiniteSet.Base.fsti(57,40-60,12); use=FStar.FiniteSet.Base.fsti(58,8-60,12)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))
               (not
                (BoxBool_proj_0
                 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))))
              ;; def=FStar.FiniteSet.Base.fsti(57,28-60,59); use=FStar.FiniteSet.Base.fsti(60,57-60,59)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(60,57-60,59)
               (Valid
                ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(60,57-60,59)
                (Prims.precedes
                 (U_succ U_zero)
                 (U_succ U_zero)
                 Prims.eqtype
                 Prims.eqtype
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(60,57-60,59)
               (Valid
                ;; def=FStar.FiniteSet.Base.fsti(58,2-60,59); use=FStar.FiniteSet.Base.fsti(60,57-60,59)
                (Prims.precedes
                 U_zero
                 U_zero
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 @x2
                 x_b7e5de572d8603e64ece0cd9fa03750b_1))))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (FStar.FiniteSet.Base.list_nonrepeating, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1)
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.list_nonrepeating
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 @x2))
       (ite
        (is-Prims.Nil @lb3)
        (BoxBool true)
        (ite
         (is-Prims.Cons @lb3)
         (Prims.op_AmpAmp
          (Prims.op_Negation
           (FStar.List.Tot.Base.mem @x1 (Prims.Cons_@hd @lb3) (Prims.Cons_@tl @lb3)))
          (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb3)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Prims.list U_zero @x0)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.list_nonrepeating))
  :named typing_FStar.FiniteSet.Base.list_nonrepeating))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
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
(declare-fun Tm_refine_dec52da308654e96a68ebbda1da2ce11 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
      ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
      (or
       ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(59,2-61,87)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(59,2-61,87)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
       (and
        ;; def=FStar.FiniteSet.Base.fst(57,25-57,26); use=FStar.FiniteSet.Base.fst(57,25-57,26)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(57,25-57,26); use=FStar.FiniteSet.Base.fst(57,25-57,26)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(59,2-61,87)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(59,2-61,87)
         (Prims.precedes
          U_zero
          U_zero
          (Prims.list U_zero @x2)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1
          x_b7e5de572d8603e64ece0cd9fa03750b_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2)))
    :qid refinement_interpretation_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_interpretation_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; haseq for Tm_refine_dec52da308654e96a68ebbda1da2ce11
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0))))
    :qid haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
(declare-fun FStar.FiniteSet.Base.remove_repeats (Term Term) Term)

(declare-fun Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named refinement_kinding_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(58,14-58,34)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(58,38-58,80)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(58,49-58,79)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(58,49-58,61)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x1))
          ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(58,67-58,79)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x3))))
        :qid refinement_interpretation_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named refinement_interpretation_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
; haseq for Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1))))
    :qid haseqTm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named haseqTm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
; xs: list a {a << a \/ a === a /\ xs << xs}   -> ys: list a {list_nonrepeating ys /\ (forall (y: a). FLT.mem y ys <==> FLT.mem y xs)}
(declare-fun Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e () Term)
; kinding_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
; interpretation_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e)
     (and
      ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e.1))
      (IsTotFun @x0)
      ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(57,25-61,87)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
(declare-fun FStar.FiniteSet.Base.remove_repeats@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT FStar.FiniteSet.Base.remove_repeats@tok @x0) @x1)
     (FStar.FiniteSet.Base.remove_repeats @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.FiniteSet.Base.remove_repeats@tok @x0) @x1))
    :qid token_correspondence_FStar.FiniteSet.Base.remove_repeats))
  :named token_correspondence_FStar.FiniteSet.Base.remove_repeats))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.FiniteSet.Base.remove_repeats@tok Tm_arrow_6ca1c4b81f12e1938cf54665aefb258e))
     ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT FStar.FiniteSet.Base.remove_repeats@tok @x1) @x2)
        (FStar.FiniteSet.Base.remove_repeats @x1 @x2))
       :pattern ((FStar.FiniteSet.Base.remove_repeats @x1 @x2))
       :qid function_token_typing_FStar.FiniteSet.Base.remove_repeats.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.remove_repeats@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.remove_repeats))
  :named function_token_typing_FStar.FiniteSet.Base.remove_repeats))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (HasType
      (FStar.FiniteSet.Base.remove_repeats @x0 @x1)
      (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.remove_repeats @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.remove_repeats))
  :named typing_FStar.FiniteSet.Base.remove_repeats))
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_24a3da4fa3468537bf3f213011744ae8 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_24a3da4fa3468537bf3f213011744ae8 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_24a3da4fa3468537bf3f213011744ae8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(59,2-61,87)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_24a3da4fa3468537bf3f213011744ae8)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(59,2-61,87)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
      ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(59,2-61,87)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(59,2-61,87)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(59,2-61,87)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1))
          ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(59,2-61,87)
          (BoxBool_proj_0
           (FStar.List.Tot.Base.mem
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x2
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        :qid refinement_interpretation_Tm_refine_24a3da4fa3468537bf3f213011744ae8.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_24a3da4fa3468537bf3f213011744ae8))
    :qid refinement_interpretation_Tm_refine_24a3da4fa3468537bf3f213011744ae8))
  :named refinement_interpretation_Tm_refine_24a3da4fa3468537bf3f213011744ae8))
; haseq for Tm_refine_24a3da4fa3468537bf3f213011744ae8
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_24a3da4fa3468537bf3f213011744ae8))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_24a3da4fa3468537bf3f213011744ae8))
(declare-fun Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(59,2-61,87)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7))
  :named refinement_kinding_Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(59,2-61,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(59,2-61,87)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
      ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(59,2-61,87)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(59,2-61,87)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(59,2-61,87)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(59,2-61,87)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2))))
        :qid refinement_interpretation_Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x2)))
    :qid refinement_interpretation_Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7))
  :named refinement_interpretation_Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7))
; haseq for Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(59,2-61,87)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x0))))
    :qid haseqTm_refine_cbc8a851c99124e63e1612e2a4ebddd7))
  :named haseqTm_refine_cbc8a851c99124e63e1612e2a4ebddd7))



; Encoding query formula : forall (k:
;   Prims.pure_post (ys:
;       Prims.list a
;         { FStar.FiniteSet.Base.list_nonrepeating ys /\
;           (forall (y: a). FStar.List.Tot.Base.mem y ys <==> FStar.List.Tot.Base.mem y xs) })).
;   (forall (x:
;       ys:
;       Prims.list a
;         { FStar.FiniteSet.Base.list_nonrepeating ys /\
;           (forall (y: a). FStar.List.Tot.Base.mem y ys <==> FStar.List.Tot.Base.mem y xs) }).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (xs == [] ==>
;     FStar.FiniteSet.Base.list_nonrepeating [] /\
;     (forall (y: a). FStar.List.Tot.Base.mem y [] <==> FStar.List.Tot.Base.mem y xs)) /\
;   (~(Nil? xs) ==>
;     (forall (b: a) (b: Prims.list a).
;         xs == b :: b ==>
;         (a << a \/ b << xs) /\
;         (forall (any_result: Prims.list a).
;             b == any_result ==>
;             (forall (any_result:
;                 ys:
;                 Prims.list a
;                   { FStar.FiniteSet.Base.list_nonrepeating ys /\
;                     (forall (y: a). FStar.List.Tot.Base.mem y ys <==> FStar.List.Tot.Base.mem y b) })
;               .
;                 FStar.FiniteSet.Base.remove_repeats b == any_result ==>
;                 (forall (k:
;                     Prims.pure_post (ys:
;                         Prims.list a
;                           { FStar.FiniteSet.Base.list_nonrepeating ys /\
;                             (forall (y: a).
;                                 FStar.List.Tot.Base.mem y ys <==> FStar.List.Tot.Base.mem y xs) })).
;                     (forall (x:
;                         ys:
;                         Prims.list a
;                           { FStar.FiniteSet.Base.list_nonrepeating ys /\
;                             (forall (y: a).
;                                 FStar.List.Tot.Base.mem y ys <==> FStar.List.Tot.Base.mem y xs) }).
;                         {:pattern Prims.guard_free (k x)}
;                         k x) ==>
;                     (FStar.List.Tot.Base.mem b b == true ==>
;                       FStar.FiniteSet.Base.list_nonrepeating any_result /\
;                       (forall (y: a).
;                           FStar.List.Tot.Base.mem y any_result <==> FStar.List.Tot.Base.mem y b) ==>
;                       FStar.FiniteSet.Base.list_nonrepeating any_result /\
;                       (forall (y: a).
;                           FStar.List.Tot.Base.mem y any_result <==> FStar.List.Tot.Base.mem y xs)) /\
;                     (~(FStar.List.Tot.Base.mem b b = true) ==>
;                       (forall (b: Prims.bool).
;                           FStar.List.Tot.Base.mem b b == b ==>
;                           FStar.FiniteSet.Base.list_nonrepeating (b :: any_result) /\
;                           (forall (y: a).
;                               FStar.List.Tot.Base.mem y (b :: any_result) <==>
;                               FStar.List.Tot.Base.mem y xs))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec remove_repeats’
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
       (HasType @x0 (Prims.pure_post U_zero Tm_refine_24a3da4fa3468537bf3f213011744ae8))
       ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(59,2-61,87)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(59,2-61,87)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(59,2-61,87)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(59,2-61,87)
      (and
       (implies
        ;; def=FStar.FiniteSet.Base.fst(57,37-57,39); use=FStar.FiniteSet.Base.fst(59,8-59,10)
        (and
         ;; def=FStar.FiniteSet.Base.fst(57,37-57,39); use=FStar.FiniteSet.Base.fst(59,8-59,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(57,37-57,39); use=FStar.FiniteSet.Base.fst(59,8-59,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.FiniteSet.Base.fst(57,37-57,39); use=FStar.FiniteSet.Base.fst(59,8-59,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(57,37-57,39); use=FStar.FiniteSet.Base.fst(59,8-59,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=FStar.FiniteSet.Base.fst(57,37-60,6); use=FStar.FiniteSet.Base.fst(59,8-60,6)
        (=
         x_b7e5de572d8603e64ece0cd9fa03750b_1
         (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(58,14-58,80); use=FStar.FiniteSet.Base.fst(60,10-60,12)
        (and
         ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(60,10-60,12)
         (or
          label_2
          ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(60,10-60,12)
          (BoxBool_proj_0
           (FStar.FiniteSet.Base.list_nonrepeating
            x_9cd1733a5204f989dbb2f01d5984df93_0
            (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
         ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(60,10-60,12)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
            ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(60,10-60,12)
            (or
             label_3
             ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(60,10-60,12)
             (iff
              ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(60,10-60,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
              ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(60,10-60,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
           :qid @query.2))))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(59,2-61,87)
        (not
         ;; def=FStar.FiniteSet.Base.fst(57,37-57,39); use=FStar.FiniteSet.Base.fst(59,8-59,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(59,2-61,87)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(59,2-61,87)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.FiniteSet.Base.fst(57,37-61,12); use=FStar.FiniteSet.Base.fst(59,8-61,12)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(59,2-61,87)
              (and
               ;; def=FStar.FiniteSet.Base.fst(57,25-61,87); use=FStar.FiniteSet.Base.fst(61,41-61,43)
               (or
                label_4
                ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(61,41-61,43)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(61,41-61,43)
                 (Prims.precedes
                  (U_succ U_zero)
                  (U_succ U_zero)
                  Prims.eqtype
                  Prims.eqtype
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(61,41-61,43)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(59,2-61,87); use=FStar.FiniteSet.Base.fst(61,41-61,43)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  @x2
                  x_b7e5de572d8603e64ece0cd9fa03750b_1)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(59,2-61,87)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.FiniteSet.Base.fst(57,37-61,12); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                   (= @x2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_refine_cbc8a851c99124e63e1612e2a4ebddd7 @x2))
                      ;; def=FStar.FiniteSet.Base.fst(61,20-61,43); use=FStar.FiniteSet.Base.fst(61,20-61,43)
                      (=
                       (FStar.FiniteSet.Base.remove_repeats x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)
                       @x4))
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType
                          @x5
                          (Prims.pure_post U_zero Tm_refine_24a3da4fa3468537bf3f213011744ae8))
                         ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                         (forall ((@x6 Term))
                          (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                           (Valid
                            ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                            (ApplyTT @x5 @x6))
                           :pattern ((ApplyTT @x5 @x6))
                           :qid @query.8)))
                        ;; def=Prims.fst(355,2-355,39); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                        (and
                         (implies
                          (and
                           ;; def=FStar.FiniteSet.Base.fst(61,50-61,63); use=FStar.FiniteSet.Base.fst(61,50-61,63)
                           (=
                            (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)
                            (BoxBool true))
                           ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                           (BoxBool_proj_0
                            (FStar.FiniteSet.Base.list_nonrepeating
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             @x4))
                           ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                              ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                              (iff
                               ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 @x4))
                               ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 @x2))))
                             :qid @query.9)))
                          ;; def=FStar.FiniteSet.Base.fst(58,14-58,80); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                          (and
                           ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                           (or
                            label_5
                            ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                            (BoxBool_proj_0
                             (FStar.FiniteSet.Base.list_nonrepeating
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              @x4)))
                           ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                              ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                              (or
                               label_6
                               ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                               (iff
                                ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  @x4))
                                ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(61,69-61,72)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
                             :qid @query.10))))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                          (not
                           ;; def=FStar.FiniteSet.Base.fst(61,50-61,63); use=FStar.FiniteSet.Base.fst(61,50-61,63)
                           (=
                            (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)
                            (BoxBool true)))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(59,2-61,87)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.bool)
                              ;; def=FStar.FiniteSet.Base.fst(61,50-61,87); use=FStar.FiniteSet.Base.fst(61,50-61,87)
                              (=
                               (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)
                               @x6))
                             ;; def=FStar.FiniteSet.Base.fst(58,14-58,80); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                             (and
                              ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                              (or
                               label_7
                               ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                               (BoxBool_proj_0
                                (FStar.FiniteSet.Base.list_nonrepeating
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x4))))
                              ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                              (forall ((@x7 Term))
                               (! (implies
                                 (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                                 (or
                                  label_8
                                  ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                                  (iff
                                   ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x4)))
                                   ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(61,78-61,87)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_1)))))
                                :qid @query.12))))
                            :qid @query.11)))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3)))))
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

; QUERY ID: (FStar.FiniteSet.Base.remove_repeats, 1)
; STATUS: unsat
