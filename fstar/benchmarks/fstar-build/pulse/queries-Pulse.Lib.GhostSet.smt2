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

(declare-fun FStar.GhostSet.as_set_ (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.GhostSet.as_set_.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.GhostSet.singleton (Universe Term Term) Term)
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.memP.fuel_instrumented (Fuel Universe Term Term Term) Term)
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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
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
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.as_set_ @u0 @x1 @x2)
     (FStar.GhostSet.as_set_.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
  :named @fuel_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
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
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.GhostSet.as_set_.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.GhostSet.as_set_.fuel_instrumented))
  :named @fuel_irrelevance_FStar.GhostSet.as_set_.fuel_instrumented))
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
; Equation for fuel-instrumented recursive function: FStar.GhostSet.as_set'
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (FStar.GhostSet.empty @u1 @x2)
        (ite
         (is-Prims.Cons @lb4)
         (FStar.GhostSet.union
          @u1
          @x2
          (FStar.GhostSet.singleton @u1 @x2 (Prims.Cons_@hd @lb4))
          (FStar.GhostSet.as_set_.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.GhostSet.as_set_.fuel_instrumented))
  :named equation_with_fuel_FStar.GhostSet.as_set_.fuel_instrumented))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Lemma: FStar.GhostSet.mem_empty
;;; Fact-ids: Name FStar.GhostSet.mem_empty; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (not (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_FStar.GhostSet.mem_empty))
  :named lemma_FStar.GhostSet.mem_empty))
; Lemma: FStar.GhostSet.mem_singleton
;;; Fact-ids: Name FStar.GhostSet.mem_singleton; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     ;; def=FStar.GhostSet.fsti(53,12-53,45); use=FStar.GhostSet.fsti(53,12-53,45)
     (iff
      ;; def=FStar.GhostSet.fsti(53,13-53,32); use=FStar.GhostSet.fsti(53,13-53,32)
      (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x3 (FStar.GhostSet.singleton @u0 @x1 @x2)))
      ;; def=FStar.GhostSet.fsti(53,38-53,44); use=FStar.GhostSet.fsti(53,38-53,44)
      (= @x2 @x3)))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x3 (FStar.GhostSet.singleton @u0 @x1 @x2)))
    :qid lemma_FStar.GhostSet.mem_singleton))
  :named lemma_FStar.GhostSet.mem_singleton))
; Lemma: FStar.GhostSet.mem_union
;;; Fact-ids: Name FStar.GhostSet.mem_union; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fsti(58,12-58,58)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4))
      (Prims.op_BarBar (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_union))
  :named lemma_FStar.GhostSet.mem_union))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType
      (FStar.GhostSet.as_set_.fuel_instrumented @u0 @u1 @x2 @x3)
      (FStar.GhostSet.set @u1 @x2)))
    :pattern ((FStar.GhostSet.as_set_.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
  :named token_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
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
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.GhostSet.as_set_ @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.as_set_))
  :named typing_FStar.GhostSet.as_set_))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(27,4-27,7); use=FStar.GhostSet.fsti(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(31,4-31,13); use=FStar.GhostSet.fsti(31,4-31,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.GhostSet.singleton @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.singleton @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.singleton))
  :named typing_FStar.GhostSet.singleton))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(32,4-32,9); use=FStar.GhostSet.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.union @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.union @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.union))
  :named typing_FStar.GhostSet.union))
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
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,5-86,10); use=Prims.fst(86,5-86,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.hasEq @u0 @x1) Prims.prop))
    :pattern ((Prims.hasEq @u0 @x1))
    :qid typing_Prims.hasEq))
  :named typing_Prims.hasEq))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
; universe local constant
(declare-fun uu___215 () Universe)
; t : Type (Type)
(declare-fun x_dbdf9845a0804ea5c0d36b308a693cbf_1 () Term)
; binder_x_dbdf9845a0804ea5c0d36b308a693cbf_1
;;; Fact-ids: 
(assert
 (! (HasType x_dbdf9845a0804ea5c0d36b308a693cbf_1 (Tm_type uu___215))
  :named binder_x_dbdf9845a0804ea5c0d36b308a693cbf_1))
; x : t (t)
(declare-fun x_ec55e9e0de133eb17a21c48d9d3f82ec_2 () Term)
; binder_x_ec55e9e0de133eb17a21c48d9d3f82ec_2
;;; Fact-ids: 
(assert
 (! (HasType x_ec55e9e0de133eb17a21c48d9d3f82ec_2 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
  :named binder_x_ec55e9e0de133eb17a21c48d9d3f82ec_2))
; uu___1 : Prims.list t (Prims.list t)
(declare-fun x_3ca35961feb9b7eab8aadf98ccbe5577_3 () Term)
; binder_x_3ca35961feb9b7eab8aadf98ccbe5577_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3ca35961feb9b7eab8aadf98ccbe5577_3
   (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
  :named binder_x_3ca35961feb9b7eab8aadf98ccbe5577_3))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.GhostSet.mem_as_set_ (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.GhostSet.mem_as_set_@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.GhostSet.mem x (FStar.GhostSet.as_set' _) <==> FStar.List.Tot.Base.memP x _) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;       (_ == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? _) ==>
;         (forall (b: t) (b: Prims.list t).
;             _ == b :: b ==>
;             (x << x \/ b << _) /\
;             (forall (any_result: Prims.list t).
;                 b == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     (FStar.GhostSet.mem x (FStar.GhostSet.as_set' b) <==>
;                       FStar.List.Tot.Base.memP x b) ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mem_as_set'’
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
   ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Lib.GhostSet.fsti(21,10-21,48); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (or
            label_2
            ;; def=Pulse.Lib.GhostSet.fsti(21,10-21,48); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
            (iff
             ;; def=Pulse.Lib.GhostSet.fsti(21,11-21,28); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
             (BoxBool_proj_0
              (FStar.GhostSet.mem
               uu___215
               x_dbdf9845a0804ea5c0d36b308a693cbf_1
               x_ec55e9e0de133eb17a21c48d9d3f82ec_2
               (FStar.GhostSet.as_set_
                uu___215
                x_dbdf9845a0804ea5c0d36b308a693cbf_1
                x_3ca35961feb9b7eab8aadf98ccbe5577_3)))
             ;; def=Pulse.Lib.GhostSet.fsti(21,34-21,47); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
             (Valid
              ;; def=Pulse.Lib.GhostSet.fsti(21,34-21,47); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
              (FStar.List.Tot.Base.memP
               uu___215
               x_dbdf9845a0804ea5c0d36b308a693cbf_1
               x_ec55e9e0de133eb17a21c48d9d3f82ec_2
               x_3ca35961feb9b7eab8aadf98ccbe5577_3)))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
         (and
          (implies
           ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (and
            ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
            (not
             ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___215
               x_dbdf9845a0804ea5c0d36b308a693cbf_1
               x_3ca35961feb9b7eab8aadf98ccbe5577_3)))
            ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
            (not
             ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___215
               x_dbdf9845a0804ea5c0d36b308a693cbf_1
               x_3ca35961feb9b7eab8aadf98ccbe5577_3))))
           label_3)
          (implies
           ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (=
            x_3ca35961feb9b7eab8aadf98ccbe5577_3
            (Prims.Nil uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (not
            ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___215
              x_dbdf9845a0804ea5c0d36b308a693cbf_1
              x_3ca35961feb9b7eab8aadf98ccbe5577_3)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
                  ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
                  (=
                   x_3ca35961feb9b7eab8aadf98ccbe5577_3
                   (Prims.Cons uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
                 (and
                  ;; def=Pulse.Lib.GhostSet.fst(20,20-22,27); use=Pulse.Lib.GhostSet.fst(22,26-22,27)
                  (or
                   label_4
                   ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(22,26-22,27)
                   (Valid
                    ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(22,26-22,27)
                    (Prims.precedes
                     uu___215
                     uu___215
                     x_dbdf9845a0804ea5c0d36b308a693cbf_1
                     x_dbdf9845a0804ea5c0d36b308a693cbf_1
                     x_ec55e9e0de133eb17a21c48d9d3f82ec_2
                     x_ec55e9e0de133eb17a21c48d9d3f82ec_2))
                   ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(22,26-22,27)
                   (Valid
                    ;; def=Pulse.Lib.GhostSet.fst(20,24-22,27); use=Pulse.Lib.GhostSet.fst(22,26-22,27)
                    (Prims.precedes
                     uu___215
                     uu___215
                     (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
                     (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
                     @x3
                     x_3ca35961feb9b7eab8aadf98ccbe5577_3)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
                      ;; def=Pulse.Lib.GhostSet.fsti(20,27-20,28); use=Pulse.Lib.GhostSet.fst(20,24-22,27)
                      (= @x3 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=Pulse.Lib.GhostSet.fsti(21,10-21,48); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
                         (iff
                          ;; def=Pulse.Lib.GhostSet.fsti(21,11-21,28); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
                          (BoxBool_proj_0
                           (FStar.GhostSet.mem
                            uu___215
                            x_dbdf9845a0804ea5c0d36b308a693cbf_1
                            x_ec55e9e0de133eb17a21c48d9d3f82ec_2
                            (FStar.GhostSet.as_set_
                             uu___215
                             x_dbdf9845a0804ea5c0d36b308a693cbf_1
                             @x3)))
                          ;; def=Pulse.Lib.GhostSet.fsti(21,34-21,47); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
                          (Valid
                           ;; def=Pulse.Lib.GhostSet.fsti(21,34-21,47); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
                           (FStar.List.Tot.Base.memP
                            uu___215
                            x_dbdf9845a0804ea5c0d36b308a693cbf_1
                            x_ec55e9e0de133eb17a21c48d9d3f82ec_2
                            @x3))))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(22,12-22,23)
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

; QUERY ID: (Pulse.Lib.GhostSet.mem_as_set', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.as_set_@tok (Universe) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostSet.as_set (Universe Term) Term)
(declare-fun Pulse.Lib.GhostSet.as_set@tok (Universe) Term)
(declare-fun Pulse.Lib.GhostSet.is_finite (Universe Term Term) Term)
(declare-fun Tm_abs_47378d02654c2b8b0f87ebe78c951678 (Universe Term Term) Term)
; l: Prims.list a -> set a
(declare-fun Tm_arrow_17f1a914ce79969081b89bcac5b70a5b (Universe) Term)
; l: list t -> Prims.GTot prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; l: list t -> set t
(declare-fun Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd (Universe) Term)
; l: list t -> set t
(declare-fun Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.as_set_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1) @x2))
    :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
    :qid @kick_partial_app_1de9a1ba22a690d530d7169790943901))
  :named @kick_partial_app_1de9a1ba22a690d530d7169790943901))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_c0bd40870201ef5a0beb2dcd9cc2e5b3))
  :named @kick_partial_app_c0bd40870201ef5a0beb2dcd9cc2e5b3))
; interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u1))
     (and
      ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.GhostSet.set @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b.1))
      (IsTotFun @x0)
      ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u1)))
    :qid FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
  :named FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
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
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,35); use=Pulse.Lib.GhostSet.fst(26,25-26,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.GhostSet.fsti(116,29-116,35); use=Pulse.Lib.GhostSet.fst(26,25-26,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=Pulse.Lib.GhostSet.fsti(24,12-24,23)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u1))
     (and
      ;; def=FStar.GhostSet.fsti(116,20-116,44); use=Pulse.Lib.GhostSet.fsti(24,12-24,23)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u1)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
; interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,44); use=Pulse.Lib.GhostSet.fsti(24,16-24,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u1 @x2))
     (and
      ;; def=FStar.GhostSet.fsti(116,29-116,44); use=Pulse.Lib.GhostSet.fsti(24,16-24,23)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.list @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (FStar.GhostSet.set @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u1 @x2)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
; Equation for Pulse.Lib.GhostSet.is_finite
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,4-26,13); use=Pulse.Lib.GhostSet.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2)
     (Prims.l_Exists @u0 (Prims.list @u0 @x1) (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid defn_equation_Pulse.Lib.GhostSet.is_finite))
  :named defn_equation_Pulse.Lib.GhostSet.is_finite))
; Equation for Pulse.Lib.GhostSet.as_set
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid equation_Pulse.Lib.GhostSet.as_set))
  :named equation_Pulse.Lib.GhostSet.as_set))
; Equation for Pulse.Lib.GhostSet.is_finite
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,4-26,13); use=Pulse.Lib.GhostSet.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
     ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 (Prims.list @u0 @x1))
        ;; def=Pulse.Lib.GhostSet.fst(26,28-26,41); use=Pulse.Lib.GhostSet.fst(26,28-26,41)
        (= @x2 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1) @x3)))
       :qid equation_Pulse.Lib.GhostSet.is_finite.1)))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostSet.is_finite))
  :named equation_Pulse.Lib.GhostSet.is_finite))
; function token typing
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.GhostSet.as_set_@tok @u0) (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u0))
    :pattern ((FStar.GhostSet.as_set_@tok @u0))
    :qid function_token_typing_FStar.GhostSet.as_set_))
  :named function_token_typing_FStar.GhostSet.as_set_))
; function token typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.GhostSet.as_set@tok @u0) (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u0))
    :pattern ((Pulse.Lib.GhostSet.as_set@tok @u0))
    :qid function_token_typing_Pulse.Lib.GhostSet.as_set))
  :named function_token_typing_Pulse.Lib.GhostSet.as_set))
; interpretation_Tm_abs_47378d02654c2b8b0f87ebe78c951678
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u1 @x2 @x3) @x0)
     (Prims.eq2
      @u1
      (FStar.GhostSet.set @u1 @x2)
      @x3
      (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u1) @x2) @x0)))
    :pattern ((ApplyTT (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
  :named interpretation_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
; kinding_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
  :named kinding_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,35); use=Pulse.Lib.GhostSet.fst(26,25-26,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; kinding_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=Pulse.Lib.GhostSet.fsti(24,12-24,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
  :named kinding_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
; kinding_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,44); use=Pulse.Lib.GhostSet.fsti(24,16-24,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
  :named kinding_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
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
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists @u0 (Prims.list @u0 @x1) (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)))
     ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 (Prims.list @u0 @x1))
        ;; def=Pulse.Lib.GhostSet.fst(26,28-26,41); use=Pulse.Lib.GhostSet.fst(26,28-26,41)
        (= @x2 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1) @x3)))
       :qid l_quant_interp_916b7666ace6c896ad1ffddaff756f92.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        @u0
        (Prims.list @u0 @x1)
        (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2))))
    :qid l_quant_interp_916b7666ace6c896ad1ffddaff756f92))
  :named l_quant_interp_916b7666ace6c896ad1ffddaff756f92))
; Name-token correspondence
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1) @x2)
       (FStar.GhostSet.as_set_ @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1) @x2))
      :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
      :qid token_correspondence_FStar.GhostSet.as_set_.1))
    :pattern ((FStar.GhostSet.as_set_@tok @u0))
    :qid token_correspondence_FStar.GhostSet.as_set_))
  :named token_correspondence_FStar.GhostSet.as_set_))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
    (forall ((@x1 Term))
     (! (= (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1) (Pulse.Lib.GhostSet.as_set @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
      :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
      :qid token_correspondence_Pulse.Lib.GhostSet.as_set.1))
    :pattern ((Pulse.Lib.GhostSet.as_set@tok @u0))
    :qid token_correspondence_Pulse.Lib.GhostSet.as_set))
  :named token_correspondence_Pulse.Lib.GhostSet.as_set))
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
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.GhostSet.as_set @u0 @x1)
      (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u0 @x1)))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid typing_Pulse.Lib.GhostSet.as_set))
  :named typing_Pulse.Lib.GhostSet.as_set))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,4-26,13); use=Pulse.Lib.GhostSet.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.GhostSet.set @u0 @x1)))
     (HasType (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostSet.is_finite))
  :named typing_Pulse.Lib.GhostSet.is_finite))
; typing_Tm_abs_47378d02654c2b8b0f87ebe78c951678
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)
     (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1))
    :pattern ((Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2))
    :qid typing_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
  :named typing_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
(push) ;; push{1
; universe local constant
(declare-fun uu___52 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_e1921bc2ac34d67f43d6891a99c10f89))
  :named @kick_partial_app_e1921bc2ac34d67f43d6891a99c10f89))
; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (Pulse.Lib.GhostSet.is_finite x <==>
;           (exists (l: Prims.list t). x == Pulse.Lib.GhostSet.as_set l)) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_prop’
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
      (and (HasType @x0 (Tm_type uu___52)) (HasType @x1 (FStar.GhostSet.set uu___52 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.GhostSet.fsti(27,41-27,83); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
              (or
               label_2
               ;; def=Pulse.Lib.GhostSet.fsti(27,41-27,83); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
               (iff
                ;; def=Pulse.Lib.GhostSet.fsti(27,42-27,53); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
                (Valid
                 ;; def=Pulse.Lib.GhostSet.fsti(27,42-27,53); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
                 (Pulse.Lib.GhostSet.is_finite uu___52 @x0 @x1))
                ;; def=Pulse.Lib.GhostSet.fsti(27,59-27,82); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
                (exists ((@x4 Term))
                 (! (and
                   (HasType @x4 (Prims.list uu___52 @x0))
                   ;; def=Pulse.Lib.GhostSet.fsti(27,69-27,82); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
                   (= @x1 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___52) @x0) @x4)))
                  :qid @query.3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(27,23-27,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
           :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_prop, 1)
; STATUS: unsat
