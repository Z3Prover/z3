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

(declare-fun FStar.List.Tot.Base.filter (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.filter.fuel_instrumented (Fuel Universe Term Term Term) Term)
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
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a -> bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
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
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.filter.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.filter.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.filter.fuel_instrumented))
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
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.filter
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Nil @u1 @x2)
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 (ApplyTT @x3 (Prims.Cons_@hd @lb5))))
          (ite
           (= @lb6 (BoxBool true))
           (Prims.Cons
            @u1
            @x2
            (Prims.Cons_@hd @lb5)
            (FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
           (FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.filter.fuel_instrumented))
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
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.filter))
  :named typing_FStar.List.Tot.Base.filter))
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
(declare-fun uu___237 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.List.Tot.Base.fst(296,2-297,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3))
  :named refinement_kinding_Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.List.Tot.Base.fst(296,2-297,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.List.Tot.Base.fst(296,2-297,23)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=FStar.List.Tot.Base.fst(296,23-296,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
         (iff
          ;; def=FStar.List.Tot.Base.fst(296,23-296,42); use=FStar.List.Tot.Base.fst(296,2-297,23)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(296,23-296,42); use=FStar.List.Tot.Base.fst(296,2-297,23)
           (FStar.List.Tot.Base.memP @u2 @x3 @x6 (FStar.List.Tot.Base.filter @u2 @x3 @x4 @x5)))
          ;; def=FStar.List.Tot.Base.fst(296,48-296,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
          (and
           ;; def=FStar.List.Tot.Base.fst(296,48-296,56); use=FStar.List.Tot.Base.fst(296,2-297,23)
           (Valid
            ;; def=FStar.List.Tot.Base.fst(296,48-296,56); use=FStar.List.Tot.Base.fst(296,2-297,23)
            (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x5))
           ;; def=FStar.List.Tot.Base.fst(296,60-296,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
           (BoxBool_proj_0 (ApplyTT @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3))
  :named refinement_interpretation_Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3))
; haseq for Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.List.Tot.Base.fst(296,2-297,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_67a48963b04c5bb6fb5cd3afb7c742a3))
  :named haseqTm_refine_67a48963b04c5bb6fb5cd3afb7c742a3))

; Encoding query formula : forall (a: Type) (f: (_: a -> Prims.bool)) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a).
;             FStar.List.Tot.Base.memP x (FStar.List.Tot.Base.filter f l) <==>
;             FStar.List.Tot.Base.memP x l /\ f x) ==>
;         p pure_result) ==>
;     (forall (b:
;         Prims.squash (forall (x: a).
;               FStar.List.Tot.Base.memP x (FStar.List.Tot.Base.filter f l) <==>
;               FStar.List.Tot.Base.memP x l /\ f x))
;         (any_result:
;         Prims.squash (forall (x: a).
;               FStar.List.Tot.Base.memP x (FStar.List.Tot.Base.filter f l) <==>
;               FStar.List.Tot.Base.memP x l /\ f x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_filter_forall’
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
       (HasType @x0 (Tm_type uu___237))
       (HasType @x1 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 uu___237))
       (HasType @x2 (Prims.list uu___237 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(296,2-297,23)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.List.Tot.Base.fst(294,12-294,64); use=FStar.List.Tot.Base.fst(296,2-297,23)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.List.Tot.Base.fst(294,23-294,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
                 (or
                  label_2
                  ;; def=FStar.List.Tot.Base.fst(294,23-294,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
                  (iff
                   ;; def=FStar.List.Tot.Base.fst(294,23-294,42); use=FStar.List.Tot.Base.fst(296,2-297,23)
                   (Valid
                    ;; def=FStar.List.Tot.Base.fst(294,23-294,42); use=FStar.List.Tot.Base.fst(296,2-297,23)
                    (FStar.List.Tot.Base.memP
                     uu___237
                     @x0
                     @x5
                     (FStar.List.Tot.Base.filter uu___237 @x0 @x1 @x2)))
                   ;; def=FStar.List.Tot.Base.fst(294,48-294,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(294,48-294,56); use=FStar.List.Tot.Base.fst(296,2-297,23)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(294,48-294,56); use=FStar.List.Tot.Base.fst(296,2-297,23)
                     (FStar.List.Tot.Base.memP uu___237 @x0 @x5 @x2))
                    ;; def=FStar.List.Tot.Base.fst(294,60-294,63); use=FStar.List.Tot.Base.fst(296,2-297,23)
                    (BoxBool_proj_0 (ApplyTT @x1 @x5))))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(296,2-297,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(296,2-297,23)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(296,2-297,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(296,2-297,23)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(296,2-297,23)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 uu___237 @x0 @x1 @x2))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(296,2-297,23)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_67a48963b04c5bb6fb5cd3afb7c742a3 uu___237 @x0 @x1 @x2))
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(296,2-297,23)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(296,2-297,23)
                (ApplyTT @x3 @x5)))
              :qid @query.5)))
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

; QUERY ID: (FStar.List.Tot.Base.mem_filter_forall, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___146 () Universe)
; 'a : Type (Type)
(declare-fun x_0045fd6f48691ed07b24dff237cddc7d_1 () Term)
; binder_x_0045fd6f48691ed07b24dff237cddc7d_1
;;; Fact-ids: 
(assert
 (! (HasType x_0045fd6f48691ed07b24dff237cddc7d_1 (Tm_type uu___146))
  :named binder_x_0045fd6f48691ed07b24dff237cddc7d_1))
; f : _: 'a -> Prims.bool (_: 'a -> Prims.bool)
(declare-fun x_cf316814c399b6e1dcb8896a0f1b32a3_2 () Term)
; _: 'a -> bool
(declare-fun Tm_arrow_29a58db74075db90350c74b8e9f66e7b (Universe) Term)
; kinding_Tm_arrow_29a58db74075db90350c74b8e9f66e7b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(303,24-304,17); use=FStar.List.Tot.Base.fst(304,8-304,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_29a58db74075db90350c74b8e9f66e7b @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_29a58db74075db90350c74b8e9f66e7b @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_29a58db74075db90350c74b8e9f66e7b))
  :named kinding_Tm_arrow_29a58db74075db90350c74b8e9f66e7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(303,24-304,17); use=FStar.List.Tot.Base.fst(304,8-304,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_29a58db74075db90350c74b8e9f66e7b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_29a58db74075db90350c74b8e9f66e7b @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_29a58db74075db90350c74b8e9f66e7b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_29a58db74075db90350c74b8e9f66e7b))
; interpretation_Tm_arrow_29a58db74075db90350c74b8e9f66e7b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(303,24-304,17); use=FStar.List.Tot.Base.fst(304,8-304,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_29a58db74075db90350c74b8e9f66e7b @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(303,24-304,17); use=FStar.List.Tot.Base.fst(304,8-304,17)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_0045fd6f48691ed07b24dff237cddc7d_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_29a58db74075db90350c74b8e9f66e7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_29a58db74075db90350c74b8e9f66e7b @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_29a58db74075db90350c74b8e9f66e7b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_29a58db74075db90350c74b8e9f66e7b))
; binder_x_cf316814c399b6e1dcb8896a0f1b32a3_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_cf316814c399b6e1dcb8896a0f1b32a3_2
   (Tm_arrow_29a58db74075db90350c74b8e9f66e7b uu___146))
  :named binder_x_cf316814c399b6e1dcb8896a0f1b32a3_2))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_c69e8beeeee807b0ad4f45f6910d503f_3 () Term)
; binder_x_c69e8beeeee807b0ad4f45f6910d503f_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_c69e8beeeee807b0ad4f45f6910d503f_3
   (Prims.list uu___146 x_0045fd6f48691ed07b24dff237cddc7d_1))
  :named binder_x_c69e8beeeee807b0ad4f45f6910d503f_3))

(declare-fun Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(304,22-306,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5))
  :named refinement_kinding_Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(304,22-306,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(304,22-306,52)
      ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(304,22-306,52)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(304,22-306,52)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_0045fd6f48691ed07b24dff237cddc7d_1)
        @x1
        x_c69e8beeeee807b0ad4f45f6910d503f_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5))
  :named refinement_interpretation_Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5))
; haseq for Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(304,22-306,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u0 @x1))))
    :qid haseqTm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5))
  :named haseqTm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5))
(declare-fun FStar.List.Tot.Base.for_all (Universe Term Term Term) Term)


; _: (_: 'a -> bool) -> _: _: list 'a {_ << l} -> bool
(declare-fun Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef (Universe) Term)
; kinding_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(303,24-306,52); use=FStar.List.Tot.Base.fst(303,14-306,52)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef))
  :named kinding_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(303,24-306,52); use=FStar.List.Tot.Base.fst(303,14-306,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef))
; interpretation_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(303,24-306,52); use=FStar.List.Tot.Base.fst(303,14-306,52)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(303,24-306,52); use=FStar.List.Tot.Base.fst(303,14-306,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x4 (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(303,24-306,52); use=FStar.List.Tot.Base.fst(303,14-306,52)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef.2))
      ;; def=FStar.List.Tot.Base.fst(303,24-306,52); use=FStar.List.Tot.Base.fst(303,14-306,52)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef))
(declare-fun FStar.List.Tot.Base.for_all@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.for_all@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.for_all@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.for_all.1))
    :pattern ((FStar.List.Tot.Base.for_all@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.for_all))
  :named token_correspondence_FStar.List.Tot.Base.for_all))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.for_all@tok @u0) (Tm_arrow_0c1ca8aa8bfe9dd59bcc7cb750fb0fef @u0))
    :pattern ((FStar.List.Tot.Base.for_all@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.for_all))
  :named function_token_typing_FStar.List.Tot.Base.for_all))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Tm_refine_2a604f8c2c92ac8c68b32f4a18ba7bf5 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.for_all))
  :named typing_FStar.List.Tot.Base.for_all))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post Prims.bool).
;             (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;             f b == true ==> b << l)))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(304,22-306,52)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(304,22-306,52)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(304,22-306,52)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(304,22-306,52)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(304,18-304,19); use=FStar.List.Tot.Base.fst(304,28-304,29)
        (and
         ;; def=FStar.List.Tot.Base.fst(304,18-304,19); use=FStar.List.Tot.Base.fst(304,28-304,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(304,18-304,19); use=FStar.List.Tot.Base.fst(304,28-304,29)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___146
            x_0045fd6f48691ed07b24dff237cddc7d_1
            x_c69e8beeeee807b0ad4f45f6910d503f_3)))
         ;; def=FStar.List.Tot.Base.fst(304,18-304,19); use=FStar.List.Tot.Base.fst(304,28-304,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(304,18-304,19); use=FStar.List.Tot.Base.fst(304,28-304,29)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___146
            x_0045fd6f48691ed07b24dff237cddc7d_1
            x_c69e8beeeee807b0ad4f45f6910d503f_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(304,22-306,52)
        (not
         ;; def=FStar.List.Tot.Base.fst(304,18-304,19); use=FStar.List.Tot.Base.fst(304,28-304,29)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___146
           x_0045fd6f48691ed07b24dff237cddc7d_1
           x_c69e8beeeee807b0ad4f45f6910d503f_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(304,22-306,52)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_0045fd6f48691ed07b24dff237cddc7d_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(304,22-306,52)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___146 x_0045fd6f48691ed07b24dff237cddc7d_1))
               ;; def=FStar.List.Tot.Base.fst(304,18-306,12); use=FStar.List.Tot.Base.fst(304,28-306,12)
               (=
                x_c69e8beeeee807b0ad4f45f6910d503f_3
                (Prims.Cons uu___146 x_0045fd6f48691ed07b24dff237cddc7d_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.bool))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(304,22-306,52)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(304,22-306,52)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(304,22-306,52)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5))
                  ;; def=FStar.List.Tot.Base.fst(306,19-306,23); use=FStar.List.Tot.Base.fst(306,19-306,23)
                  (= (ApplyTT x_cf316814c399b6e1dcb8896a0f1b32a3_2 @x1) (BoxBool true)))
                 ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(306,39-306,41)
                 (or
                  label_2
                  ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(306,39-306,41)
                  (Valid
                   ;; def=FStar.List.Tot.Base.fst(304,22-306,52); use=FStar.List.Tot.Base.fst(306,39-306,41)
                   (Prims.precedes
                    uu___146
                    uu___146
                    (Prims.list uu___146 x_0045fd6f48691ed07b24dff237cddc7d_1)
                    (Prims.list uu___146 x_0045fd6f48691ed07b24dff237cddc7d_1)
                    @x2
                    x_c69e8beeeee807b0ad4f45f6910d503f_3))))
                :qid @query.4)))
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

; QUERY ID: (FStar.List.Tot.Base.for_all, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.for_all (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.for_all.fuel_instrumented (Fuel Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.for_all; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.for_all.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.for_all.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.for_all.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.for_all; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.for_all.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.for_all.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.for_all.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.for_all.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.for_all.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.for_all
;;; Fact-ids: Name FStar.List.Tot.Base.for_all; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.for_all.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (BoxBool true)
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 (ApplyTT @x3 (Prims.Cons_@hd @lb5))))
          (ite
           (= @lb6 (BoxBool true))
           (FStar.List.Tot.Base.for_all.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5))
           (BoxBool false)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.for_all.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.for_all.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.for_all.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.for_all; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.for_all.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.List.Tot.Base.for_all.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.for_all.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.for_all.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.for_all; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(304,8-304,15); use=FStar.List.Tot.Base.fst(304,8-304,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.for_all @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.for_all))
  :named typing_FStar.List.Tot.Base.for_all))
(push) ;; push{1
; universe local constant
(declare-fun uu___356 () Universe)
; a : Type (Type)
(declare-fun x_9e0d6360c99322ee6d9c13978503a22f_1 () Term)
; binder_x_9e0d6360c99322ee6d9c13978503a22f_1
;;; Fact-ids: 
(assert
 (! (HasType x_9e0d6360c99322ee6d9c13978503a22f_1 (Tm_type uu___356))
  :named binder_x_9e0d6360c99322ee6d9c13978503a22f_1))
; f : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_99236537e9ebc76e75fe8f539b61b52a_2 () Term)
; _: a -> bool
(declare-fun Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 (Universe) Term)
; kinding_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(310,4-311,20); use=FStar.List.Tot.Base.fst(311,7-311,20)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8))
  :named kinding_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(310,4-311,20); use=FStar.List.Tot.Base.fst(311,7-311,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8))
; interpretation_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(310,4-311,20); use=FStar.List.Tot.Base.fst(311,7-311,20)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(310,4-311,20); use=FStar.List.Tot.Base.fst(311,7-311,20)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9e0d6360c99322ee6d9c13978503a22f_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_4573cdebc633884cadf7b5beabdb87d8))
; binder_x_99236537e9ebc76e75fe8f539b61b52a_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_99236537e9ebc76e75fe8f539b61b52a_2
   (Tm_arrow_4573cdebc633884cadf7b5beabdb87d8 uu___356))
  :named binder_x_99236537e9ebc76e75fe8f539b61b52a_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_a676f9276ad1e33a042a420d97e6a852_3 () Term)
; binder_x_a676f9276ad1e33a042a420d97e6a852_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a676f9276ad1e33a042a420d97e6a852_3
   (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1))
  :named binder_x_a676f9276ad1e33a042a420d97e6a852_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Tot.Base.for_all_mem (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Tot.Base.for_all_mem@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.List.Tot.Base.for_all f l <==> (forall (x: a). FStar.List.Tot.Base.memP x l ==> f x)) ==>
;       p pure_result) ==>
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
;                     (FStar.List.Tot.Base.for_all f b <==>
;                       (forall (x: a). FStar.List.Tot.Base.memP x b ==> f x)) ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_all_mem’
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
   ;; def=FStar.List.Tot.Base.fst(315,2-317,29); use=FStar.List.Tot.Base.fst(315,2-317,29)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(315,2-317,29)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Tot.Base.fst(314,2-314,50); use=FStar.List.Tot.Base.fst(315,2-317,29)
           (or
            label_2
            ;; def=FStar.List.Tot.Base.fst(314,2-314,50); use=FStar.List.Tot.Base.fst(315,2-317,29)
            (iff
             ;; def=FStar.List.Tot.Base.fst(314,3-314,14); use=FStar.List.Tot.Base.fst(315,2-317,29)
             (BoxBool_proj_0
              (FStar.List.Tot.Base.for_all
               uu___356
               x_9e0d6360c99322ee6d9c13978503a22f_1
               x_99236537e9ebc76e75fe8f539b61b52a_2
               x_a676f9276ad1e33a042a420d97e6a852_3))
             ;; def=FStar.List.Tot.Base.fst(314,20-314,49); use=FStar.List.Tot.Base.fst(315,2-317,29)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 x_9e0d6360c99322ee6d9c13978503a22f_1)
                 ;; def=FStar.List.Tot.Base.fst(314,32-314,40); use=FStar.List.Tot.Base.fst(315,2-317,29)
                 (Valid
                  ;; def=FStar.List.Tot.Base.fst(314,32-314,40); use=FStar.List.Tot.Base.fst(315,2-317,29)
                  (FStar.List.Tot.Base.memP
                   uu___356
                   x_9e0d6360c99322ee6d9c13978503a22f_1
                   @x2
                   x_a676f9276ad1e33a042a420d97e6a852_3)))
                ;; def=FStar.List.Tot.Base.fst(314,45-314,48); use=FStar.List.Tot.Base.fst(315,2-317,29)
                (BoxBool_proj_0 (ApplyTT x_99236537e9ebc76e75fe8f539b61b52a_2 @x2)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(315,2-317,29)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(315,2-317,29)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(315,2-317,29)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(315,2-317,29)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(315,2-317,29)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(315,2-317,29)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(315,2-317,29)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(315,2-317,29)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(315,2-317,29)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(315,2-317,29)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(315,2-317,29)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(312,3-312,4); use=FStar.List.Tot.Base.fst(315,8-315,9)
           (and
            ;; def=FStar.List.Tot.Base.fst(312,3-312,4); use=FStar.List.Tot.Base.fst(315,8-315,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(312,3-312,4); use=FStar.List.Tot.Base.fst(315,8-315,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___356
               x_9e0d6360c99322ee6d9c13978503a22f_1
               x_a676f9276ad1e33a042a420d97e6a852_3)))
            ;; def=FStar.List.Tot.Base.fst(312,3-312,4); use=FStar.List.Tot.Base.fst(315,8-315,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(312,3-312,4); use=FStar.List.Tot.Base.fst(315,8-315,9)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___356
               x_9e0d6360c99322ee6d9c13978503a22f_1
               x_a676f9276ad1e33a042a420d97e6a852_3))))
           label_3)
          (implies
           ;; def=FStar.List.Tot.Base.fst(312,3-316,6); use=FStar.List.Tot.Base.fst(315,8-316,6)
           (=
            x_a676f9276ad1e33a042a420d97e6a852_3
            (Prims.Nil uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(315,2-317,29)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(315,2-317,29)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(315,2-317,29)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(315,2-317,29)
           (not
            ;; def=FStar.List.Tot.Base.fst(312,3-312,4); use=FStar.List.Tot.Base.fst(315,8-315,9)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___356
              x_9e0d6360c99322ee6d9c13978503a22f_1
              x_a676f9276ad1e33a042a420d97e6a852_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(315,2-317,29)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9e0d6360c99322ee6d9c13978503a22f_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(315,2-317,29)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1))
                  ;; def=FStar.List.Tot.Base.fst(312,3-317,10); use=FStar.List.Tot.Base.fst(315,8-317,10)
                  (=
                   x_a676f9276ad1e33a042a420d97e6a852_3
                   (Prims.Cons uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(315,2-317,29)
                 (and
                  ;; def=FStar.List.Tot.Base.fst(315,2-317,29); use=FStar.List.Tot.Base.fst(317,28-317,29)
                  (or
                   label_4
                   ;; def=FStar.List.Tot.Base.fst(315,2-317,29); use=FStar.List.Tot.Base.fst(317,28-317,29)
                   (Valid
                    ;; def=FStar.List.Tot.Base.fst(315,2-317,29); use=FStar.List.Tot.Base.fst(317,28-317,29)
                    (Prims.precedes
                     uu___356
                     uu___356
                     (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1)
                     (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1)
                     @x3
                     x_a676f9276ad1e33a042a420d97e6a852_3)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(315,2-317,29)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_1))
                      ;; def=FStar.List.Tot.Base.fst(312,3-317,10); use=FStar.List.Tot.Base.fst(315,2-317,29)
                      (= @x3 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(317,14-317,25)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.List.Tot.Base.fst(314,2-314,50); use=FStar.List.Tot.Base.fst(317,14-317,25)
                         (iff
                          ;; def=FStar.List.Tot.Base.fst(314,3-314,14); use=FStar.List.Tot.Base.fst(317,14-317,25)
                          (BoxBool_proj_0
                           (FStar.List.Tot.Base.for_all
                            uu___356
                            x_9e0d6360c99322ee6d9c13978503a22f_1
                            x_99236537e9ebc76e75fe8f539b61b52a_2
                            @x3))
                          ;; def=FStar.List.Tot.Base.fst(314,20-314,49); use=FStar.List.Tot.Base.fst(317,14-317,25)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 x_9e0d6360c99322ee6d9c13978503a22f_1)
                              ;; def=FStar.List.Tot.Base.fst(314,32-314,40); use=FStar.List.Tot.Base.fst(317,14-317,25)
                              (Valid
                               ;; def=FStar.List.Tot.Base.fst(314,32-314,40); use=FStar.List.Tot.Base.fst(317,14-317,25)
                               (FStar.List.Tot.Base.memP
                                uu___356
                                x_9e0d6360c99322ee6d9c13978503a22f_1
                                @x6
                                @x3)))
                             ;; def=FStar.List.Tot.Base.fst(314,45-314,48); use=FStar.List.Tot.Base.fst(317,14-317,25)
                             (BoxBool_proj_0 (ApplyTT x_99236537e9ebc76e75fe8f539b61b52a_2 @x6)))
                            :qid @query.10))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(317,14-317,25)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(317,14-317,25)
                         (ApplyTT @x1 @x5)))
                       :qid @query.9)))
                    :qid @query.8))))
                :qid @query.7)))
             :qid @query.6)))))
        :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.for_all_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
(push) ;; push{1
; universe local constant
(declare-fun uu___125 () Universe)
; a : Type (Type)
(declare-fun x_d256aa37117d289aad093c1160290d6d_1 () Term)
; binder_x_d256aa37117d289aad093c1160290d6d_1
;;; Fact-ids: 
(assert
 (! (HasType x_d256aa37117d289aad093c1160290d6d_1 (Tm_type uu___125))
  :named binder_x_d256aa37117d289aad093c1160290d6d_1))
; pre : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_5cb0ceef4fdc7adf2937eca2169822fa_2 () Term)
; _: a -> prop
(declare-fun Tm_arrow_6ca0003e543db743b6b47823d998440b (Universe) Term)
; kinding_Tm_arrow_6ca0003e543db743b6b47823d998440b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(322,31-323,19); use=FStar.List.Tot.Base.fst(323,8-323,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_6ca0003e543db743b6b47823d998440b @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_6ca0003e543db743b6b47823d998440b @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_6ca0003e543db743b6b47823d998440b))
  :named kinding_Tm_arrow_6ca0003e543db743b6b47823d998440b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(322,31-323,19); use=FStar.List.Tot.Base.fst(323,8-323,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6ca0003e543db743b6b47823d998440b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6ca0003e543db743b6b47823d998440b @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_6ca0003e543db743b6b47823d998440b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_6ca0003e543db743b6b47823d998440b))
; interpretation_Tm_arrow_6ca0003e543db743b6b47823d998440b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(322,31-323,19); use=FStar.List.Tot.Base.fst(323,8-323,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6ca0003e543db743b6b47823d998440b @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(322,31-323,19); use=FStar.List.Tot.Base.fst(323,8-323,19)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_d256aa37117d289aad093c1160290d6d_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_6ca0003e543db743b6b47823d998440b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6ca0003e543db743b6b47823d998440b @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_6ca0003e543db743b6b47823d998440b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_6ca0003e543db743b6b47823d998440b))
; binder_x_5cb0ceef4fdc7adf2937eca2169822fa_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_5cb0ceef4fdc7adf2937eca2169822fa_2
   (Tm_arrow_6ca0003e543db743b6b47823d998440b uu___125))
  :named binder_x_5cb0ceef4fdc7adf2937eca2169822fa_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_f2bcdbe8b1a47cd5107b5281fef42798_3 () Term)
; binder_x_f2bcdbe8b1a47cd5107b5281fef42798_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f2bcdbe8b1a47cd5107b5281fef42798_3
   (Prims.list uu___125 x_d256aa37117d289aad093c1160290d6d_1))
  :named binder_x_f2bcdbe8b1a47cd5107b5281fef42798_3))

(declare-fun Tm_refine_64e48aa607e366c70f438c8ac0cf4912 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(324,2-326,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_64e48aa607e366c70f438c8ac0cf4912))
  :named refinement_kinding_Tm_refine_64e48aa607e366c70f438c8ac0cf4912))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(324,2-326,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(324,2-326,35)
      ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(324,2-326,35)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(324,2-326,35)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_d256aa37117d289aad093c1160290d6d_1)
        @x1
        x_f2bcdbe8b1a47cd5107b5281fef42798_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_64e48aa607e366c70f438c8ac0cf4912))
  :named refinement_interpretation_Tm_refine_64e48aa607e366c70f438c8ac0cf4912))
; haseq for Tm_refine_64e48aa607e366c70f438c8ac0cf4912
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(324,2-326,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u0 @x1))))
    :qid haseqTm_refine_64e48aa607e366c70f438c8ac0cf4912))
  :named haseqTm_refine_64e48aa607e366c70f438c8ac0cf4912))
(declare-fun FStar.List.Tot.Base.for_allP (Universe Term Term Term) Term)


; _: (_: a -> prop) -> _: _: list a {_ << l} -> prop
(declare-fun Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b (Universe) Term)
; kinding_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(322,15-326,35); use=FStar.List.Tot.Base.fst(322,26-326,35)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b))
  :named kinding_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(322,15-326,35); use=FStar.List.Tot.Base.fst(322,26-326,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b))
; interpretation_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(322,15-326,35); use=FStar.List.Tot.Base.fst(322,26-326,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(322,15-326,35); use=FStar.List.Tot.Base.fst(322,26-326,35)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x4 (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(322,15-326,35); use=FStar.List.Tot.Base.fst(322,26-326,35)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b.2))
      ;; def=FStar.List.Tot.Base.fst(322,15-326,35); use=FStar.List.Tot.Base.fst(322,26-326,35)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b))
(declare-fun FStar.List.Tot.Base.for_allP@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.for_allP@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.for_allP@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.for_allP.1))
    :pattern ((FStar.List.Tot.Base.for_allP@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.for_allP))
  :named token_correspondence_FStar.List.Tot.Base.for_allP))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.for_allP@tok @u0)
     (Tm_arrow_af767b90b9d86ef4b175ea8fed51ee5b @u0))
    :pattern ((FStar.List.Tot.Base.for_allP@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.for_allP))
  :named function_token_typing_FStar.List.Tot.Base.for_allP))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Tm_refine_64e48aa607e366c70f438c8ac0cf4912 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.for_allP))
  :named typing_FStar.List.Tot.Base.for_allP))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.prop).
;   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: a) (b: Prims.list a). l == b :: b ==> pre b ==> b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_allP’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.prop))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(324,2-326,35)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(324,2-326,35)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(324,2-326,35)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(324,2-326,35)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(323,24-323,25); use=FStar.List.Tot.Base.fst(324,8-324,9)
        (and
         ;; def=FStar.List.Tot.Base.fst(323,24-323,25); use=FStar.List.Tot.Base.fst(324,8-324,9)
         (not
          ;; def=FStar.List.Tot.Base.fst(323,24-323,25); use=FStar.List.Tot.Base.fst(324,8-324,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___125
            x_d256aa37117d289aad093c1160290d6d_1
            x_f2bcdbe8b1a47cd5107b5281fef42798_3)))
         ;; def=FStar.List.Tot.Base.fst(323,24-323,25); use=FStar.List.Tot.Base.fst(324,8-324,9)
         (not
          ;; def=FStar.List.Tot.Base.fst(323,24-323,25); use=FStar.List.Tot.Base.fst(324,8-324,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___125
            x_d256aa37117d289aad093c1160290d6d_1
            x_f2bcdbe8b1a47cd5107b5281fef42798_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(324,2-326,35)
        (not
         ;; def=FStar.List.Tot.Base.fst(323,24-323,25); use=FStar.List.Tot.Base.fst(324,8-324,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___125
           x_d256aa37117d289aad093c1160290d6d_1
           x_f2bcdbe8b1a47cd5107b5281fef42798_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(324,2-326,35)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_d256aa37117d289aad093c1160290d6d_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(324,2-326,35)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___125 x_d256aa37117d289aad093c1160290d6d_1))
               ;; def=FStar.List.Tot.Base.fst(323,24-326,8); use=FStar.List.Tot.Base.fst(324,8-326,8)
               (=
                x_f2bcdbe8b1a47cd5107b5281fef42798_3
                (Prims.Cons uu___125 x_d256aa37117d289aad093c1160290d6d_1 @x1 @x2))
               ;; def=FStar.List.Tot.Base.fst(326,12-326,17); use=FStar.List.Tot.Base.fst(326,12-326,17)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(326,12-326,17); use=FStar.List.Tot.Base.fst(326,12-326,17)
                (ApplyTT x_5cb0ceef4fdc7adf2937eca2169822fa_2 @x1)))
              ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(326,34-326,35)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(326,34-326,35)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(324,2-326,35); use=FStar.List.Tot.Base.fst(326,34-326,35)
                (Prims.precedes
                 uu___125
                 uu___125
                 (Prims.list uu___125 x_d256aa37117d289aad093c1160290d6d_1)
                 (Prims.list uu___125 x_d256aa37117d289aad093c1160290d6d_1)
                 @x2
                 x_f2bcdbe8b1a47cd5107b5281fef42798_3))))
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

; QUERY ID: (FStar.List.Tot.Base.for_allP, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.for_allP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.for_allP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.for_allP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.for_allP.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.for_allP.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.for_allP.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.for_allP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.for_allP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.for_allP.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.for_allP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.for_allP.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.for_allP.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.for_allP
;;; Fact-ids: Name FStar.List.Tot.Base.for_allP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.for_allP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        Prims.l_True
        (ite
         (is-Prims.Cons @lb5)
         (Prims.l_and
          (ApplyTT @x3 (Prims.Cons_@hd @lb5))
          (FStar.List.Tot.Base.for_allP.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.for_allP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.for_allP.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.for_allP.fuel_instrumented))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.for_allP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.for_allP.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.List.Tot.Base.for_allP.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.for_allP.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.for_allP.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.for_allP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(323,8-323,16); use=FStar.List.Tot.Base.fst(323,8-323,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.for_allP @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.for_allP))
  :named typing_FStar.List.Tot.Base.for_allP))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___191 () Universe)
; a : Type (Type)
(declare-fun x_2a4841f1e9501652cc203c17a18e31c9_1 () Term)
; binder_x_2a4841f1e9501652cc203c17a18e31c9_1
;;; Fact-ids: 
(assert
 (! (HasType x_2a4841f1e9501652cc203c17a18e31c9_1 (Tm_type uu___191))
  :named binder_x_2a4841f1e9501652cc203c17a18e31c9_1))
; pre : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_d0bab35d6e7f32218dcf2dd2c27e41b2_2 () Term)
; _: a -> prop
(declare-fun Tm_arrow_77b17f3dce2281735a6683d4a25620a2 (Universe) Term)
; kinding_Tm_arrow_77b17f3dce2281735a6683d4a25620a2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(332,12-334,22); use=FStar.List.Tot.Base.fst(334,8-334,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_77b17f3dce2281735a6683d4a25620a2))
  :named kinding_Tm_arrow_77b17f3dce2281735a6683d4a25620a2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(332,12-334,22); use=FStar.List.Tot.Base.fst(334,8-334,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_77b17f3dce2281735a6683d4a25620a2))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_77b17f3dce2281735a6683d4a25620a2))
; interpretation_Tm_arrow_77b17f3dce2281735a6683d4a25620a2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(332,12-334,22); use=FStar.List.Tot.Base.fst(334,8-334,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(332,12-334,22); use=FStar.List.Tot.Base.fst(334,8-334,22)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_2a4841f1e9501652cc203c17a18e31c9_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_77b17f3dce2281735a6683d4a25620a2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_77b17f3dce2281735a6683d4a25620a2))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_77b17f3dce2281735a6683d4a25620a2))
; binder_x_d0bab35d6e7f32218dcf2dd2c27e41b2_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d0bab35d6e7f32218dcf2dd2c27e41b2_2
   (Tm_arrow_77b17f3dce2281735a6683d4a25620a2 uu___191))
  :named binder_x_d0bab35d6e7f32218dcf2dd2c27e41b2_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_b3603e5149f587abcc4924a99987368c_3 () Term)
; binder_x_b3603e5149f587abcc4924a99987368c_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_b3603e5149f587abcc4924a99987368c_3
   (Prims.list uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1))
  :named binder_x_b3603e5149f587abcc4924a99987368c_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Tot.Base.for_allP_eq (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Tot.Base.for_allP_eq@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.List.Tot.Base.for_allP pre l <==>
;         (forall (x: a). FStar.List.Tot.Base.memP x l ==> pre x)) ==>
;       p pure_result) ==>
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
;                     (FStar.List.Tot.Base.for_allP pre b <==>
;                       (forall (x: a). FStar.List.Tot.Base.memP x b ==> pre x)) ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_allP_eq’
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
   ;; def=FStar.List.Tot.Base.fst(335,2-337,29); use=FStar.List.Tot.Base.fst(335,2-337,29)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(335,2-337,29)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Tot.Base.fst(333,8-333,60); use=FStar.List.Tot.Base.fst(335,2-337,29)
           (or
            label_2
            ;; def=FStar.List.Tot.Base.fst(333,8-333,60); use=FStar.List.Tot.Base.fst(335,2-337,29)
            (iff
             ;; def=FStar.List.Tot.Base.fst(333,9-333,23); use=FStar.List.Tot.Base.fst(335,2-337,29)
             (Valid
              ;; def=FStar.List.Tot.Base.fst(333,9-333,23); use=FStar.List.Tot.Base.fst(335,2-337,29)
              (FStar.List.Tot.Base.for_allP
               uu___191
               x_2a4841f1e9501652cc203c17a18e31c9_1
               x_d0bab35d6e7f32218dcf2dd2c27e41b2_2
               x_b3603e5149f587abcc4924a99987368c_3))
             ;; def=FStar.List.Tot.Base.fst(333,29-333,59); use=FStar.List.Tot.Base.fst(335,2-337,29)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 x_2a4841f1e9501652cc203c17a18e31c9_1)
                 ;; def=FStar.List.Tot.Base.fst(333,40-333,48); use=FStar.List.Tot.Base.fst(335,2-337,29)
                 (Valid
                  ;; def=FStar.List.Tot.Base.fst(333,40-333,48); use=FStar.List.Tot.Base.fst(335,2-337,29)
                  (FStar.List.Tot.Base.memP
                   uu___191
                   x_2a4841f1e9501652cc203c17a18e31c9_1
                   @x2
                   x_b3603e5149f587abcc4924a99987368c_3)))
                ;; def=FStar.List.Tot.Base.fst(333,53-333,58); use=FStar.List.Tot.Base.fst(335,2-337,29)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(333,53-333,58); use=FStar.List.Tot.Base.fst(335,2-337,29)
                 (ApplyTT x_d0bab35d6e7f32218dcf2dd2c27e41b2_2 @x2)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(335,2-337,29)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(335,2-337,29)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(335,2-337,29)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(335,2-337,29)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(335,2-337,29)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(335,2-337,29)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(335,2-337,29)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(335,2-337,29)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(335,2-337,29)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(335,2-337,29)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(335,2-337,29)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(334,27-334,28); use=FStar.List.Tot.Base.fst(335,8-335,9)
           (and
            ;; def=FStar.List.Tot.Base.fst(334,27-334,28); use=FStar.List.Tot.Base.fst(335,8-335,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(334,27-334,28); use=FStar.List.Tot.Base.fst(335,8-335,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___191
               x_2a4841f1e9501652cc203c17a18e31c9_1
               x_b3603e5149f587abcc4924a99987368c_3)))
            ;; def=FStar.List.Tot.Base.fst(334,27-334,28); use=FStar.List.Tot.Base.fst(335,8-335,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(334,27-334,28); use=FStar.List.Tot.Base.fst(335,8-335,9)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___191
               x_2a4841f1e9501652cc203c17a18e31c9_1
               x_b3603e5149f587abcc4924a99987368c_3))))
           label_3)
          (implies
           ;; def=FStar.List.Tot.Base.fst(334,27-336,6); use=FStar.List.Tot.Base.fst(335,8-336,6)
           (=
            x_b3603e5149f587abcc4924a99987368c_3
            (Prims.Nil uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(335,2-337,29)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(335,2-337,29)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(335,2-337,29)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(335,2-337,29)
           (not
            ;; def=FStar.List.Tot.Base.fst(334,27-334,28); use=FStar.List.Tot.Base.fst(335,8-335,9)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___191
              x_2a4841f1e9501652cc203c17a18e31c9_1
              x_b3603e5149f587abcc4924a99987368c_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(335,2-337,29)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_2a4841f1e9501652cc203c17a18e31c9_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(335,2-337,29)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1))
                  ;; def=FStar.List.Tot.Base.fst(334,27-337,8); use=FStar.List.Tot.Base.fst(335,8-337,8)
                  (=
                   x_b3603e5149f587abcc4924a99987368c_3
                   (Prims.Cons uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(335,2-337,29)
                 (and
                  ;; def=FStar.List.Tot.Base.fst(335,2-337,29); use=FStar.List.Tot.Base.fst(337,28-337,29)
                  (or
                   label_4
                   ;; def=FStar.List.Tot.Base.fst(335,2-337,29); use=FStar.List.Tot.Base.fst(337,28-337,29)
                   (Valid
                    ;; def=FStar.List.Tot.Base.fst(335,2-337,29); use=FStar.List.Tot.Base.fst(337,28-337,29)
                    (Prims.precedes
                     uu___191
                     uu___191
                     (Prims.list uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1)
                     (Prims.list uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1)
                     @x3
                     x_b3603e5149f587abcc4924a99987368c_3)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(335,2-337,29)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___191 x_2a4841f1e9501652cc203c17a18e31c9_1))
                      ;; def=FStar.List.Tot.Base.fst(332,21-337,8); use=FStar.List.Tot.Base.fst(335,2-337,29)
                      (= @x3 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(337,12-337,23)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.List.Tot.Base.fst(333,8-333,60); use=FStar.List.Tot.Base.fst(337,12-337,23)
                         (iff
                          ;; def=FStar.List.Tot.Base.fst(333,9-333,23); use=FStar.List.Tot.Base.fst(337,12-337,23)
                          (Valid
                           ;; def=FStar.List.Tot.Base.fst(333,9-333,23); use=FStar.List.Tot.Base.fst(337,12-337,23)
                           (FStar.List.Tot.Base.for_allP
                            uu___191
                            x_2a4841f1e9501652cc203c17a18e31c9_1
                            x_d0bab35d6e7f32218dcf2dd2c27e41b2_2
                            @x3))
                          ;; def=FStar.List.Tot.Base.fst(333,29-333,59); use=FStar.List.Tot.Base.fst(337,12-337,23)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 x_2a4841f1e9501652cc203c17a18e31c9_1)
                              ;; def=FStar.List.Tot.Base.fst(333,40-333,48); use=FStar.List.Tot.Base.fst(337,12-337,23)
                              (Valid
                               ;; def=FStar.List.Tot.Base.fst(333,40-333,48); use=FStar.List.Tot.Base.fst(337,12-337,23)
                               (FStar.List.Tot.Base.memP
                                uu___191
                                x_2a4841f1e9501652cc203c17a18e31c9_1
                                @x6
                                @x3)))
                             ;; def=FStar.List.Tot.Base.fst(333,53-333,58); use=FStar.List.Tot.Base.fst(337,12-337,23)
                             (Valid
                              ;; def=FStar.List.Tot.Base.fst(333,53-333,58); use=FStar.List.Tot.Base.fst(337,12-337,23)
                              (ApplyTT x_d0bab35d6e7f32218dcf2dd2c27e41b2_2 @x6)))
                            :qid @query.10))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(337,12-337,23)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(337,12-337,23)
                         (ApplyTT @x1 @x5)))
                       :qid @query.9)))
                    :qid @query.8))))
                :qid @query.7)))
             :qid @query.6)))))
        :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.for_allP_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: 'a -> list 'b
(declare-fun Tm_arrow_830e60c453fadc3a1c96c0feaf194486 (Term Universe Term Universe) Term)
; interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486
;;; Fact-ids: Name FStar.List.Tot.Base.concatMap; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (Prims.list @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x1 @u2 @x3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
; kinding_Tm_arrow_830e60c453fadc3a1c96c0feaf194486
;;; Fact-ids: Name FStar.List.Tot.Base.concatMap; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
  :named kinding_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
(push) ;; push{1
; universe local constant
(declare-fun uu___154 () Universe)
; universe local constant
(declare-fun uu___153 () Universe)
; 'a : Type (Type)
(declare-fun x_fc870cc92d3a6ead5ba82e8a2cbc1538_2 () Term)
; binder_x_fc870cc92d3a6ead5ba82e8a2cbc1538_2
;;; Fact-ids: 
(assert
 (! (HasType x_fc870cc92d3a6ead5ba82e8a2cbc1538_2 (Tm_type uu___154))
  :named binder_x_fc870cc92d3a6ead5ba82e8a2cbc1538_2))
; 'b : Type (Type)
(declare-fun x_1cba9383f4de5e001addf053ad56b9ed_3 () Term)
; binder_x_1cba9383f4de5e001addf053ad56b9ed_3
;;; Fact-ids: 
(assert
 (! (HasType x_1cba9383f4de5e001addf053ad56b9ed_3 (Tm_type uu___153))
  :named binder_x_1cba9383f4de5e001addf053ad56b9ed_3))
; f : _: 'a -> Prims.list 'b (_: 'a -> Prims.list 'b)
(declare-fun x_91f456bc36db737d0da2cf854c72f995_4 () Term)
; _: 'a -> list 'b
(declare-fun Tm_arrow_e08d6164f98b55322510de03c73d6eea (Universe Universe) Term)
; kinding_Tm_arrow_e08d6164f98b55322510de03c73d6eea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(344,24-345,17); use=FStar.List.Tot.Base.fst(345,8-345,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_e08d6164f98b55322510de03c73d6eea @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_e08d6164f98b55322510de03c73d6eea @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_e08d6164f98b55322510de03c73d6eea))
  :named kinding_Tm_arrow_e08d6164f98b55322510de03c73d6eea))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(344,24-345,17); use=FStar.List.Tot.Base.fst(345,8-345,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e08d6164f98b55322510de03c73d6eea @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e08d6164f98b55322510de03c73d6eea @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_e08d6164f98b55322510de03c73d6eea))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_e08d6164f98b55322510de03c73d6eea))
; interpretation_Tm_arrow_e08d6164f98b55322510de03c73d6eea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(344,24-345,17); use=FStar.List.Tot.Base.fst(345,8-345,17)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e08d6164f98b55322510de03c73d6eea @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(344,24-345,17); use=FStar.List.Tot.Base.fst(345,8-345,17)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2)
         (HasType (ApplyTT @x0 @x3) (Prims.list @u1 x_1cba9383f4de5e001addf053ad56b9ed_3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e08d6164f98b55322510de03c73d6eea.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e08d6164f98b55322510de03c73d6eea @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e08d6164f98b55322510de03c73d6eea))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e08d6164f98b55322510de03c73d6eea))
; binder_x_91f456bc36db737d0da2cf854c72f995_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_91f456bc36db737d0da2cf854c72f995_4
   (Tm_arrow_e08d6164f98b55322510de03c73d6eea uu___153 uu___154))
  :named binder_x_91f456bc36db737d0da2cf854c72f995_4))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_8c41b8f8ae5a07d5451f869fb6f72a2c_5 () Term)
; binder_x_8c41b8f8ae5a07d5451f869fb6f72a2c_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_8c41b8f8ae5a07d5451f869fb6f72a2c_5
   (Prims.list uu___154 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2))
  :named binder_x_8c41b8f8ae5a07d5451f869fb6f72a2c_5))

(declare-fun Tm_refine_352ed92796112869d2e1ce247469f093 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(345,22-347,44)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_352ed92796112869d2e1ce247469f093 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_352ed92796112869d2e1ce247469f093 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_352ed92796112869d2e1ce247469f093))
  :named refinement_kinding_Tm_refine_352ed92796112869d2e1ce247469f093))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(345,22-347,44)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_352ed92796112869d2e1ce247469f093 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(345,22-347,44)
      ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(345,22-347,44)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(345,22-347,44)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2)
        @x1
        x_8c41b8f8ae5a07d5451f869fb6f72a2c_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_352ed92796112869d2e1ce247469f093 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_352ed92796112869d2e1ce247469f093))
  :named refinement_interpretation_Tm_refine_352ed92796112869d2e1ce247469f093))
; haseq for Tm_refine_352ed92796112869d2e1ce247469f093
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(345,22-347,44)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_352ed92796112869d2e1ce247469f093 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_352ed92796112869d2e1ce247469f093 @u0 @x1))))
    :qid haseqTm_refine_352ed92796112869d2e1ce247469f093))
  :named haseqTm_refine_352ed92796112869d2e1ce247469f093))
(declare-fun FStar.List.Tot.Base.collect (Universe Universe Term Term Term Term) Term)


; _: (_: 'a -> list 'b) -> _: _: list 'a {_ << l} -> list 'b
(declare-fun Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc (Universe Universe) Term)
; kinding_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc))
  :named kinding_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc))
; interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x3 @u2 @x4 @u1))
          (HasType @x6 (Tm_refine_352ed92796112869d2e1ce247469f093 @u1 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (Prims.list @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc.2))
      ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc.3))
      ;; def=FStar.List.Tot.Base.fst(344,24-347,44); use=FStar.List.Tot.Base.fst(344,14-347,44)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc))
(declare-fun FStar.List.Tot.Base.collect@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(345,8-345,15); use=FStar.List.Tot.Base.fst(345,8-345,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(345,8-345,15); use=FStar.List.Tot.Base.fst(345,8-345,15)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.collect@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.List.Tot.Base.collect @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.collect@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.List.Tot.Base.collect @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.List.Tot.Base.collect.1))
    :pattern ((FStar.List.Tot.Base.collect@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.collect))
  :named token_correspondence_FStar.List.Tot.Base.collect))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(345,8-345,15); use=FStar.List.Tot.Base.fst(345,8-345,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.collect@tok @u0 @u1)
     (Tm_arrow_c46ece84cd64386c1bfcf3856ab450fc @u0 @u1))
    :pattern ((FStar.List.Tot.Base.collect@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.collect))
  :named function_token_typing_FStar.List.Tot.Base.collect))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(345,8-345,15); use=FStar.List.Tot.Base.fst(345,8-345,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x2 @u1 @x3 @u0))
      (HasType @x5 (Tm_refine_352ed92796112869d2e1ce247469f093 @u0 @x2)))
     (HasType (FStar.List.Tot.Base.collect @u0 @u1 @x2 @x3 @x4 @x5) (Prims.list @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.collect @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.List.Tot.Base.collect))
  :named typing_FStar.List.Tot.Base.collect))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'b)).
;   (forall (x: Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: 'a) (b: Prims.list 'a). l == b :: b ==> b << l))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post uu___153 (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(345,22-347,44)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(345,22-347,44)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(345,22-347,44)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(345,22-347,44)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(345,18-345,19); use=FStar.List.Tot.Base.fst(345,28-345,29)
        (and
         ;; def=FStar.List.Tot.Base.fst(345,18-345,19); use=FStar.List.Tot.Base.fst(345,28-345,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(345,18-345,19); use=FStar.List.Tot.Base.fst(345,28-345,29)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___154
            x_fc870cc92d3a6ead5ba82e8a2cbc1538_2
            x_8c41b8f8ae5a07d5451f869fb6f72a2c_5)))
         ;; def=FStar.List.Tot.Base.fst(345,18-345,19); use=FStar.List.Tot.Base.fst(345,28-345,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(345,18-345,19); use=FStar.List.Tot.Base.fst(345,28-345,29)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___154
            x_fc870cc92d3a6ead5ba82e8a2cbc1538_2
            x_8c41b8f8ae5a07d5451f869fb6f72a2c_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(345,22-347,44)
        (not
         ;; def=FStar.List.Tot.Base.fst(345,18-345,19); use=FStar.List.Tot.Base.fst(345,28-345,29)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___154
           x_fc870cc92d3a6ead5ba82e8a2cbc1538_2
           x_8c41b8f8ae5a07d5451f869fb6f72a2c_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(345,22-347,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(345,22-347,44)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___154 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2))
               ;; def=FStar.List.Tot.Base.fst(345,18-347,12); use=FStar.List.Tot.Base.fst(345,28-347,12)
               (=
                x_8c41b8f8ae5a07d5451f869fb6f72a2c_5
                (Prims.Cons uu___154 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(347,41-347,43)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(347,41-347,43)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(345,22-347,44); use=FStar.List.Tot.Base.fst(347,41-347,43)
                (Prims.precedes
                 uu___154
                 uu___154
                 (Prims.list uu___154 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2)
                 (Prims.list uu___154 x_fc870cc92d3a6ead5ba82e8a2cbc1538_2)
                 @x2
                 x_8c41b8f8ae5a07d5451f869fb6f72a2c_5))))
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

; QUERY ID: (FStar.List.Tot.Base.collect, 1)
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
(declare-fun uu___153 () Universe)
; 'a : Type (Type)
(declare-fun x_1cba9383f4de5e001addf053ad56b9ed_1 () Term)
; binder_x_1cba9383f4de5e001addf053ad56b9ed_1
;;; Fact-ids: 
(assert
 (! (HasType x_1cba9383f4de5e001addf053ad56b9ed_1 (Tm_type uu___153))
  :named binder_x_1cba9383f4de5e001addf053ad56b9ed_1))
; p : _: 'a -> Prims.bool (_: 'a -> Prims.bool)
(declare-fun x_8072410dc07dc742f40ebcb24af3aa36_2 () Term)
; _: 'a -> bool
(declare-fun Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 (Universe) Term)
; kinding_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(354,24-355,17); use=FStar.List.Tot.Base.fst(355,8-355,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0))
  :named kinding_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(354,24-355,17); use=FStar.List.Tot.Base.fst(355,8-355,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0))
; interpretation_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(354,24-355,17); use=FStar.List.Tot.Base.fst(355,8-355,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(354,24-355,17); use=FStar.List.Tot.Base.fst(355,8-355,17)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_1cba9383f4de5e001addf053ad56b9ed_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0))
; binder_x_8072410dc07dc742f40ebcb24af3aa36_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_8072410dc07dc742f40ebcb24af3aa36_2
   (Tm_arrow_1ca0e7d6ab18e0bcf99244d03ef90ba0 uu___153))
  :named binder_x_8072410dc07dc742f40ebcb24af3aa36_2))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_85806e92fbfd5cfc31ac3c88f7be618a_3 () Term)
; binder_x_85806e92fbfd5cfc31ac3c88f7be618a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_85806e92fbfd5cfc31ac3c88f7be618a_3
   (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1))
  :named binder_x_85806e92fbfd5cfc31ac3c88f7be618a_3))

(declare-fun Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(355,22-357,54)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa))
  :named refinement_kinding_Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(355,22-357,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(355,22-357,54)
      ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(355,22-357,54)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(355,22-357,54)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_1cba9383f4de5e001addf053ad56b9ed_1)
        @x1
        x_85806e92fbfd5cfc31ac3c88f7be618a_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa))
  :named refinement_interpretation_Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa))
; haseq for Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(355,22-357,54)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u0 @x1))))
    :qid haseqTm_refine_15e55f0ce988ffd28e232aed7f7f19fa))
  :named haseqTm_refine_15e55f0ce988ffd28e232aed7f7f19fa))
(declare-fun FStar.List.Tot.Base.tryFind (Universe Term Term Term) Term)


; _: (_: 'a -> bool) -> _: _: list 'a {_ << l} -> option 'a
(declare-fun Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 (Universe) Term)
; kinding_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(354,24-357,54); use=FStar.List.Tot.Base.fst(354,14-357,54)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1))
  :named kinding_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(354,24-357,54); use=FStar.List.Tot.Base.fst(354,14-357,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1))
; interpretation_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(354,24-357,54); use=FStar.List.Tot.Base.fst(354,14-357,54)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(354,24-357,54); use=FStar.List.Tot.Base.fst(354,14-357,54)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x4 (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.Pervasives.Native.option @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(354,24-357,54); use=FStar.List.Tot.Base.fst(354,14-357,54)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1.2))
      ;; def=FStar.List.Tot.Base.fst(354,24-357,54); use=FStar.List.Tot.Base.fst(354,14-357,54)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1))
(declare-fun FStar.List.Tot.Base.tryFind@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(355,8-355,15); use=FStar.List.Tot.Base.fst(355,8-355,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(355,8-355,15); use=FStar.List.Tot.Base.fst(355,8-355,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.tryFind@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.tryFind @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.tryFind@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.tryFind @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.tryFind.1))
    :pattern ((FStar.List.Tot.Base.tryFind@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.tryFind))
  :named token_correspondence_FStar.List.Tot.Base.tryFind))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(355,8-355,15); use=FStar.List.Tot.Base.fst(355,8-355,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.tryFind@tok @u0) (Tm_arrow_7d73c985dcfd19b4442688606c2b5cf1 @u0))
    :pattern ((FStar.List.Tot.Base.tryFind@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.tryFind))
  :named function_token_typing_FStar.List.Tot.Base.tryFind))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(355,8-355,15); use=FStar.List.Tot.Base.fst(355,8-355,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Tm_refine_15e55f0ce988ffd28e232aed7f7f19fa @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tryFind @u0 @x1 @x2 @x3) (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tryFind @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.tryFind))
  :named typing_FStar.List.Tot.Base.tryFind))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'a)).
;   (forall (x: FStar.Pervasives.Native.option 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'a)).
;             (forall (x: FStar.Pervasives.Native.option 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(p b = true) ==> (forall (b: Prims.bool). p b == b ==> b << l))))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___153
         (FStar.Pervasives.Native.option uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(355,22-357,54)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(355,22-357,54)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(355,22-357,54)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(355,22-357,54)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(355,18-355,19); use=FStar.List.Tot.Base.fst(355,28-355,29)
        (and
         ;; def=FStar.List.Tot.Base.fst(355,18-355,19); use=FStar.List.Tot.Base.fst(355,28-355,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(355,18-355,19); use=FStar.List.Tot.Base.fst(355,28-355,29)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___153
            x_1cba9383f4de5e001addf053ad56b9ed_1
            x_85806e92fbfd5cfc31ac3c88f7be618a_3)))
         ;; def=FStar.List.Tot.Base.fst(355,18-355,19); use=FStar.List.Tot.Base.fst(355,28-355,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(355,18-355,19); use=FStar.List.Tot.Base.fst(355,28-355,29)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___153
            x_1cba9383f4de5e001addf053ad56b9ed_1
            x_85806e92fbfd5cfc31ac3c88f7be618a_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(355,22-357,54)
        (not
         ;; def=FStar.List.Tot.Base.fst(355,18-355,19); use=FStar.List.Tot.Base.fst(355,28-355,29)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___153
           x_1cba9383f4de5e001addf053ad56b9ed_1
           x_85806e92fbfd5cfc31ac3c88f7be618a_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(355,22-357,54)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_1cba9383f4de5e001addf053ad56b9ed_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(355,22-357,54)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1))
               ;; def=FStar.List.Tot.Base.fst(355,18-357,12); use=FStar.List.Tot.Base.fst(355,28-357,12)
               (=
                x_85806e92fbfd5cfc31ac3c88f7be618a_3
                (Prims.Cons uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___153
                    (FStar.Pervasives.Native.option uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1)))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(355,22-357,54)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(355,22-357,54)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(355,22-357,54)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5))
                  ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(355,22-357,54)
                  (not
                   ;; def=FStar.List.Tot.Base.fst(357,19-357,23); use=FStar.List.Tot.Base.fst(357,19-357,23)
                   (= (ApplyTT x_8072410dc07dc742f40ebcb24af3aa36_2 @x1) (BoxBool true))))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(355,22-357,54)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.bool)
                     ;; def=FStar.List.Tot.Base.fst(357,19-357,54); use=FStar.List.Tot.Base.fst(357,19-357,54)
                     (= (ApplyTT x_8072410dc07dc742f40ebcb24af3aa36_2 @x1) @x4))
                    ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(357,52-357,54)
                    (or
                     label_2
                     ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(357,52-357,54)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(355,22-357,54); use=FStar.List.Tot.Base.fst(357,52-357,54)
                      (Prims.precedes
                       uu___153
                       uu___153
                       (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1)
                       (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_1)
                       @x2
                       x_85806e92fbfd5cfc31ac3c88f7be618a_3))))
                   :qid @query.6)))
                :qid @query.4)))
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

; QUERY ID: (FStar.List.Tot.Base.tryFind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___183 () Universe)
; universe local constant
(declare-fun uu___182 () Universe)
; 'a : Type (Type)
(declare-fun x_bc89ff57d4707c8bdeeb5b49debabe30_2 () Term)
; binder_x_bc89ff57d4707c8bdeeb5b49debabe30_2
;;; Fact-ids: 
(assert
 (! (HasType x_bc89ff57d4707c8bdeeb5b49debabe30_2 (Tm_type uu___183))
  :named binder_x_bc89ff57d4707c8bdeeb5b49debabe30_2))
; 'b : Type (Type)
(declare-fun x_e125126c39e1cb092d21820a425c2938_3 () Term)
; binder_x_e125126c39e1cb092d21820a425c2938_3
;;; Fact-ids: 
(assert
 (! (HasType x_e125126c39e1cb092d21820a425c2938_3 (Tm_type uu___182))
  :named binder_x_e125126c39e1cb092d21820a425c2938_3))
; f : _: 'a -> FStar.Pervasives.Native.option 'b (_: 'a -> FStar.Pervasives.Native.option 'b)
(declare-fun x_255f3033e6905bd157cf7310f9f33d8e_4 () Term)
; _: 'a -> option 'b
(declare-fun Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 (Universe Universe) Term)
; kinding_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012))
  :named kinding_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012))
; interpretation_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_bc89ff57d4707c8bdeeb5b49debabe30_2)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option @u1 x_e125126c39e1cb092d21820a425c2938_3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012))
; binder_x_255f3033e6905bd157cf7310f9f33d8e_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_255f3033e6905bd157cf7310f9f33d8e_4
   (Tm_arrow_18a75a112b5e2b3e0c03a9d1e75f0012 uu___182 uu___183))
  :named binder_x_255f3033e6905bd157cf7310f9f33d8e_4))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_f843240ea75506d8c23943e6cce644f5_5 () Term)
; binder_x_f843240ea75506d8c23943e6cce644f5_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_f843240ea75506d8c23943e6cce644f5_5
   (Prims.list uu___183 x_bc89ff57d4707c8bdeeb5b49debabe30_2))
  :named binder_x_f843240ea75506d8c23943e6cce644f5_5))
; _: 'a -> option 'b
(declare-fun Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d (Term Universe Term Universe) Term)
; kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-363,47); use=FStar.List.Tot.Base.fst(363,14-364,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-363,47); use=FStar.List.Tot.Base.fst(363,14-364,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u3 @x4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
; interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-363,47); use=FStar.List.Tot.Base.fst(363,14-364,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(363,24-363,47); use=FStar.List.Tot.Base.fst(363,14-364,15)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.Native.option @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x1 @u2 @x3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
(declare-fun Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(364,22-369,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8e36afbc6271de8006f2e1ad0ac83584))
  :named refinement_kinding_Tm_refine_8e36afbc6271de8006f2e1ad0ac83584))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(364,22-369,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(364,22-369,31)
      ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(364,22-369,31)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(364,22-369,31)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_bc89ff57d4707c8bdeeb5b49debabe30_2)
        @x1
        x_f843240ea75506d8c23943e6cce644f5_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_8e36afbc6271de8006f2e1ad0ac83584))
  :named refinement_interpretation_Tm_refine_8e36afbc6271de8006f2e1ad0ac83584))
; haseq for Tm_refine_8e36afbc6271de8006f2e1ad0ac83584
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(364,22-369,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u0 @x1))))
    :qid haseqTm_refine_8e36afbc6271de8006f2e1ad0ac83584))
  :named haseqTm_refine_8e36afbc6271de8006f2e1ad0ac83584))
(declare-fun FStar.List.Tot.Base.tryPick (Universe Universe Term Term Term Term) Term)


; _: (_: 'a -> option 'b) -> _: _: list 'a {_ << l} -> option 'b
(declare-fun Tm_arrow_1bb588deee3ab44b1dba793912d4f672 (Universe Universe) Term)
; kinding_Tm_arrow_1bb588deee3ab44b1dba793912d4f672
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_1bb588deee3ab44b1dba793912d4f672))
  :named kinding_Tm_arrow_1bb588deee3ab44b1dba793912d4f672))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_1bb588deee3ab44b1dba793912d4f672))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_1bb588deee3ab44b1dba793912d4f672))
; interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u2 @x4 @u1))
          (HasType @x6 (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u1 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.Pervasives.Native.option @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672.2))
      ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672.3))
      ;; def=FStar.List.Tot.Base.fst(363,24-369,31); use=FStar.List.Tot.Base.fst(363,14-369,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_1bb588deee3ab44b1dba793912d4f672))
(declare-fun FStar.List.Tot.Base.tryPick@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(364,8-364,15); use=FStar.List.Tot.Base.fst(364,8-364,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(364,8-364,15); use=FStar.List.Tot.Base.fst(364,8-364,15)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.tryPick@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.List.Tot.Base.tryPick @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.tryPick@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.List.Tot.Base.tryPick @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.List.Tot.Base.tryPick.1))
    :pattern ((FStar.List.Tot.Base.tryPick@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.tryPick))
  :named token_correspondence_FStar.List.Tot.Base.tryPick))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(364,8-364,15); use=FStar.List.Tot.Base.fst(364,8-364,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.tryPick@tok @u0 @u1)
     (Tm_arrow_1bb588deee3ab44b1dba793912d4f672 @u0 @u1))
    :pattern ((FStar.List.Tot.Base.tryPick@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.tryPick))
  :named function_token_typing_FStar.List.Tot.Base.tryPick))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(364,8-364,15); use=FStar.List.Tot.Base.fst(364,8-364,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u1 @x3 @u0))
      (HasType @x5 (Tm_refine_8e36afbc6271de8006f2e1ad0ac83584 @u0 @x2)))
     (HasType
      (FStar.List.Tot.Base.tryPick @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.option @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.tryPick @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.List.Tot.Base.tryPick))
  :named typing_FStar.List.Tot.Base.tryPick))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;   (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;             (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;             (~(Some? (f b)) /\ ~(None? (f b)) ==> Prims.l_False) /\
;             (~(Some? (f b)) ==> f b == FStar.Pervasives.Native.None ==> b << l))))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___182
         (FStar.Pervasives.Native.option uu___182 x_e125126c39e1cb092d21820a425c2938_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(364,22-369,31)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(364,22-369,31)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(364,22-369,31)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(364,22-369,31)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(364,18-364,19); use=FStar.List.Tot.Base.fst(364,28-364,29)
        (and
         ;; def=FStar.List.Tot.Base.fst(364,18-364,19); use=FStar.List.Tot.Base.fst(364,28-364,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(364,18-364,19); use=FStar.List.Tot.Base.fst(364,28-364,29)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___183
            x_bc89ff57d4707c8bdeeb5b49debabe30_2
            x_f843240ea75506d8c23943e6cce644f5_5)))
         ;; def=FStar.List.Tot.Base.fst(364,18-364,19); use=FStar.List.Tot.Base.fst(364,28-364,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(364,18-364,19); use=FStar.List.Tot.Base.fst(364,28-364,29)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___183
            x_bc89ff57d4707c8bdeeb5b49debabe30_2
            x_f843240ea75506d8c23943e6cce644f5_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(364,22-369,31)
        (not
         ;; def=FStar.List.Tot.Base.fst(364,18-364,19); use=FStar.List.Tot.Base.fst(364,28-364,29)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___183
           x_bc89ff57d4707c8bdeeb5b49debabe30_2
           x_f843240ea75506d8c23943e6cce644f5_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(364,22-369,31)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_bc89ff57d4707c8bdeeb5b49debabe30_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(364,22-369,31)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___183 x_bc89ff57d4707c8bdeeb5b49debabe30_2))
               ;; def=FStar.List.Tot.Base.fst(364,18-366,12); use=FStar.List.Tot.Base.fst(364,28-366,12)
               (=
                x_f843240ea75506d8c23943e6cce644f5_5
                (Prims.Cons uu___183 x_bc89ff57d4707c8bdeeb5b49debabe30_2 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___182
                    (FStar.Pervasives.Native.option uu___182 x_e125126c39e1cb092d21820a425c2938_3)))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(364,22-369,31)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(364,22-369,31)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(364,22-369,31)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(364,22-369,31)
                 (and
                  (implies
                   ;; def=FStar.List.Tot.Base.fst(367,13-367,17); use=FStar.List.Tot.Base.fst(367,13-367,17)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(367,13-367,17); use=FStar.List.Tot.Base.fst(367,13-367,17)
                    (not
                     ;; def=FStar.List.Tot.Base.fst(367,13-367,17); use=FStar.List.Tot.Base.fst(367,13-367,17)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_Some
                       uu___182
                       x_e125126c39e1cb092d21820a425c2938_3
                       (ApplyTT x_255f3033e6905bd157cf7310f9f33d8e_4 @x1))))
                    ;; def=FStar.List.Tot.Base.fst(367,13-367,17); use=FStar.List.Tot.Base.fst(367,13-367,17)
                    (not
                     ;; def=FStar.List.Tot.Base.fst(367,13-367,17); use=FStar.List.Tot.Base.fst(367,13-367,17)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_None
                       uu___182
                       x_e125126c39e1cb092d21820a425c2938_3
                       (ApplyTT x_255f3033e6905bd157cf7310f9f33d8e_4 @x1)))))
                   label_2)
                  (implies
                   ;; def=Prims.fst(355,18-355,39); use=FStar.List.Tot.Base.fst(364,22-369,31)
                   (and
                    ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(364,22-369,31)
                    (not
                     ;; def=FStar.List.Tot.Base.fst(367,13-367,17); use=FStar.List.Tot.Base.fst(367,13-367,17)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_Some
                       uu___182
                       x_e125126c39e1cb092d21820a425c2938_3
                       (ApplyTT x_255f3033e6905bd157cf7310f9f33d8e_4 @x1))))
                    ;; def=FStar.List.Tot.Base.fst(367,13-369,15); use=FStar.List.Tot.Base.fst(367,13-369,15)
                    (=
                     (ApplyTT x_255f3033e6905bd157cf7310f9f33d8e_4 @x1)
                     (FStar.Pervasives.Native.None uu___182 x_e125126c39e1cb092d21820a425c2938_3)))
                   ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(369,29-369,31)
                   (or
                    label_3
                    ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(369,29-369,31)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(364,22-369,31); use=FStar.List.Tot.Base.fst(369,29-369,31)
                     (Prims.precedes
                      uu___183
                      uu___183
                      (Prims.list uu___183 x_bc89ff57d4707c8bdeeb5b49debabe30_2)
                      (Prims.list uu___183 x_bc89ff57d4707c8bdeeb5b49debabe30_2)
                      @x2
                      x_f843240ea75506d8c23943e6cce644f5_5))))))
                :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.tryPick, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: 'a -> option 'b
(declare-fun Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d (Term Universe Term Universe) Term)
; interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d
;;; Fact-ids: Name FStar.List.Tot.Base.tryPick; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.Native.option @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x1 @u2 @x3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
; kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d
;;; Fact-ids: Name FStar.List.Tot.Base.tryPick; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(363,24-364,17); use=FStar.List.Tot.Base.fst(364,8-364,17)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
(push) ;; push{1
; universe local constant
(declare-fun uu___199 () Universe)
; universe local constant
(declare-fun uu___198 () Universe)
; 'a : Type (Type)
(declare-fun x_7ee37615a9b14c12bd58d3b5aa7f8afa_2 () Term)
; binder_x_7ee37615a9b14c12bd58d3b5aa7f8afa_2
;;; Fact-ids: 
(assert
 (! (HasType x_7ee37615a9b14c12bd58d3b5aa7f8afa_2 (Tm_type uu___199))
  :named binder_x_7ee37615a9b14c12bd58d3b5aa7f8afa_2))
; 'b : Type (Type)
(declare-fun x_cc3e19e731381d28437f8dd929303fb2_3 () Term)
; binder_x_cc3e19e731381d28437f8dd929303fb2_3
;;; Fact-ids: 
(assert
 (! (HasType x_cc3e19e731381d28437f8dd929303fb2_3 (Tm_type uu___198))
  :named binder_x_cc3e19e731381d28437f8dd929303fb2_3))
; f : _: 'a -> FStar.Pervasives.Native.option 'b (_: 'a -> FStar.Pervasives.Native.option 'b)
(declare-fun x_8be2725ba442d0d721768b41a340ee9c_4 () Term)
; _: 'a -> option 'b
(declare-fun Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed (Universe Universe) Term)
; kinding_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(374,23-375,16); use=FStar.List.Tot.Base.fst(375,8-375,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed))
  :named kinding_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(374,23-375,16); use=FStar.List.Tot.Base.fst(375,8-375,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed))
; interpretation_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(374,23-375,16); use=FStar.List.Tot.Base.fst(375,8-375,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(374,23-375,16); use=FStar.List.Tot.Base.fst(375,8-375,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option @u1 x_cc3e19e731381d28437f8dd929303fb2_3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed))
; binder_x_8be2725ba442d0d721768b41a340ee9c_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_8be2725ba442d0d721768b41a340ee9c_4
   (Tm_arrow_6d45d17007bd69ca7edbfa970ff813ed uu___198 uu___199))
  :named binder_x_8be2725ba442d0d721768b41a340ee9c_4))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_f445431df3261ad875b5de9e53863c4f_5 () Term)
; binder_x_f445431df3261ad875b5de9e53863c4f_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_f445431df3261ad875b5de9e53863c4f_5
   (Prims.list uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2))
  :named binder_x_f445431df3261ad875b5de9e53863c4f_5))

(declare-fun Tm_refine_061b09b67492dbab9867b02864f29f51 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(375,21-380,30)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_061b09b67492dbab9867b02864f29f51 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_061b09b67492dbab9867b02864f29f51 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_061b09b67492dbab9867b02864f29f51))
  :named refinement_kinding_Tm_refine_061b09b67492dbab9867b02864f29f51))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(375,21-380,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_061b09b67492dbab9867b02864f29f51 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(375,21-380,30)
      ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(375,21-380,30)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(375,21-380,30)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
        @x1
        x_f445431df3261ad875b5de9e53863c4f_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_061b09b67492dbab9867b02864f29f51 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_061b09b67492dbab9867b02864f29f51))
  :named refinement_interpretation_Tm_refine_061b09b67492dbab9867b02864f29f51))
; haseq for Tm_refine_061b09b67492dbab9867b02864f29f51
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(375,21-380,30)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_061b09b67492dbab9867b02864f29f51 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_061b09b67492dbab9867b02864f29f51 @u0 @x1))))
    :qid haseqTm_refine_061b09b67492dbab9867b02864f29f51))
  :named haseqTm_refine_061b09b67492dbab9867b02864f29f51))
(declare-fun FStar.List.Tot.Base.choose (Universe Universe Term Term Term Term) Term)


; _: (_: 'a -> option 'b) -> _: _: list 'a {_ << l} -> list 'b
(declare-fun Tm_arrow_529e853acd33374e7eccdfb81ac87c49 (Universe Universe) Term)
; kinding_Tm_arrow_529e853acd33374e7eccdfb81ac87c49
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_529e853acd33374e7eccdfb81ac87c49))
  :named kinding_Tm_arrow_529e853acd33374e7eccdfb81ac87c49))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_529e853acd33374e7eccdfb81ac87c49))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_529e853acd33374e7eccdfb81ac87c49))
; interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u2 @x4 @u1))
          (HasType @x6 (Tm_refine_061b09b67492dbab9867b02864f29f51 @u1 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (Prims.list @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49.2))
      ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49.3))
      ;; def=FStar.List.Tot.Base.fst(374,23-380,30); use=FStar.List.Tot.Base.fst(374,13-380,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_529e853acd33374e7eccdfb81ac87c49))
(declare-fun FStar.List.Tot.Base.choose@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(375,8-375,14); use=FStar.List.Tot.Base.fst(375,8-375,14)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(375,8-375,14); use=FStar.List.Tot.Base.fst(375,8-375,14)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.choose@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.List.Tot.Base.choose @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.choose@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.List.Tot.Base.choose @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.List.Tot.Base.choose.1))
    :pattern ((FStar.List.Tot.Base.choose@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.choose))
  :named token_correspondence_FStar.List.Tot.Base.choose))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(375,8-375,14); use=FStar.List.Tot.Base.fst(375,8-375,14)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.choose@tok @u0 @u1)
     (Tm_arrow_529e853acd33374e7eccdfb81ac87c49 @u0 @u1))
    :pattern ((FStar.List.Tot.Base.choose@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.choose))
  :named function_token_typing_FStar.List.Tot.Base.choose))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(375,8-375,14); use=FStar.List.Tot.Base.fst(375,8-375,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u1 @x3 @u0))
      (HasType @x5 (Tm_refine_061b09b67492dbab9867b02864f29f51 @u0 @x2)))
     (HasType (FStar.List.Tot.Base.choose @u0 @u1 @x2 @x3 @x4 @x5) (Prims.list @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.choose @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.List.Tot.Base.choose))
  :named typing_FStar.List.Tot.Base.choose))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'b)).
;   (forall (x: Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post (Prims.list 'b)).
;             (forall (x: Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;             (~(Some? (f b)) /\ ~(None? (f b)) ==> Prims.l_False) /\
;             (forall (b: 'b). f b == FStar.Pervasives.Native.Some b ==> b << l) /\
;             (~(Some? (f b)) ==> f b == FStar.Pervasives.Native.None ==> b << l))))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post uu___198 (Prims.list uu___198 x_cc3e19e731381d28437f8dd929303fb2_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(375,21-380,30)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(375,21-380,30)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(375,21-380,30)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(375,21-380,30)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(375,17-375,18); use=FStar.List.Tot.Base.fst(375,27-375,28)
        (and
         ;; def=FStar.List.Tot.Base.fst(375,17-375,18); use=FStar.List.Tot.Base.fst(375,27-375,28)
         (not
          ;; def=FStar.List.Tot.Base.fst(375,17-375,18); use=FStar.List.Tot.Base.fst(375,27-375,28)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___199
            x_7ee37615a9b14c12bd58d3b5aa7f8afa_2
            x_f445431df3261ad875b5de9e53863c4f_5)))
         ;; def=FStar.List.Tot.Base.fst(375,17-375,18); use=FStar.List.Tot.Base.fst(375,27-375,28)
         (not
          ;; def=FStar.List.Tot.Base.fst(375,17-375,18); use=FStar.List.Tot.Base.fst(375,27-375,28)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___199
            x_7ee37615a9b14c12bd58d3b5aa7f8afa_2
            x_f445431df3261ad875b5de9e53863c4f_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(375,21-380,30)
        (not
         ;; def=FStar.List.Tot.Base.fst(375,17-375,18); use=FStar.List.Tot.Base.fst(375,27-375,28)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___199
           x_7ee37615a9b14c12bd58d3b5aa7f8afa_2
           x_f445431df3261ad875b5de9e53863c4f_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(375,21-380,30)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(375,21-380,30)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2))
               ;; def=FStar.List.Tot.Base.fst(375,17-377,12); use=FStar.List.Tot.Base.fst(375,27-377,12)
               (=
                x_f445431df3261ad875b5de9e53863c4f_5
                (Prims.Cons uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___198
                    (Prims.list uu___198 x_cc3e19e731381d28437f8dd929303fb2_3)))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(375,21-380,30)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(375,21-380,30)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(375,21-380,30)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(375,21-380,30)
                 (and
                  (implies
                   ;; def=FStar.List.Tot.Base.fst(378,13-378,17); use=FStar.List.Tot.Base.fst(378,13-378,17)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(378,13-378,17); use=FStar.List.Tot.Base.fst(378,13-378,17)
                    (not
                     ;; def=FStar.List.Tot.Base.fst(378,13-378,17); use=FStar.List.Tot.Base.fst(378,13-378,17)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_Some
                       uu___198
                       x_cc3e19e731381d28437f8dd929303fb2_3
                       (ApplyTT x_8be2725ba442d0d721768b41a340ee9c_4 @x1))))
                    ;; def=FStar.List.Tot.Base.fst(378,13-378,17); use=FStar.List.Tot.Base.fst(378,13-378,17)
                    (not
                     ;; def=FStar.List.Tot.Base.fst(378,13-378,17); use=FStar.List.Tot.Base.fst(378,13-378,17)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_None
                       uu___198
                       x_cc3e19e731381d28437f8dd929303fb2_3
                       (ApplyTT x_8be2725ba442d0d721768b41a340ee9c_4 @x1)))))
                   label_2)
                  ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(375,21-380,30)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_cc3e19e731381d28437f8dd929303fb2_3)
                      ;; def=FStar.List.Tot.Base.fst(378,13-379,17); use=FStar.List.Tot.Base.fst(378,13-379,17)
                      (=
                       (ApplyTT x_8be2725ba442d0d721768b41a340ee9c_4 @x1)
                       (FStar.Pervasives.Native.Some
                        uu___198
                        x_cc3e19e731381d28437f8dd929303fb2_3
                        @x4)))
                     ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(379,34-379,36)
                     (or
                      label_3
                      ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(379,34-379,36)
                      (Valid
                       ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(379,34-379,36)
                       (Prims.precedes
                        uu___199
                        uu___199
                        (Prims.list uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
                        (Prims.list uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
                        @x2
                        x_f445431df3261ad875b5de9e53863c4f_5))))
                    :qid @query.6))
                  (implies
                   ;; def=Prims.fst(355,18-355,39); use=FStar.List.Tot.Base.fst(375,21-380,30)
                   (and
                    ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(375,21-380,30)
                    (not
                     ;; def=FStar.List.Tot.Base.fst(378,13-378,17); use=FStar.List.Tot.Base.fst(378,13-378,17)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_Some
                       uu___198
                       x_cc3e19e731381d28437f8dd929303fb2_3
                       (ApplyTT x_8be2725ba442d0d721768b41a340ee9c_4 @x1))))
                    ;; def=FStar.List.Tot.Base.fst(378,13-380,15); use=FStar.List.Tot.Base.fst(378,13-380,15)
                    (=
                     (ApplyTT x_8be2725ba442d0d721768b41a340ee9c_4 @x1)
                     (FStar.Pervasives.Native.None uu___198 x_cc3e19e731381d28437f8dd929303fb2_3)))
                   ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(380,28-380,30)
                   (or
                    label_4
                    ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(380,28-380,30)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(375,21-380,30); use=FStar.List.Tot.Base.fst(380,28-380,30)
                     (Prims.precedes
                      uu___199
                      uu___199
                      (Prims.list uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
                      (Prims.list uu___199 x_7ee37615a9b14c12bd58d3b5aa7f8afa_2)
                      @x2
                      x_f445431df3261ad875b5de9e53863c4f_5))))))
                :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.choose, 1)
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
(declare-fun uu___258 () Universe)
; 'a : Type (Type)
(declare-fun x_42e72ac337fe6335285ab90569a009c0_1 () Term)
; binder_x_42e72ac337fe6335285ab90569a009c0_1
;;; Fact-ids: 
(assert
 (! (HasType x_42e72ac337fe6335285ab90569a009c0_1 (Tm_type uu___258))
  :named binder_x_42e72ac337fe6335285ab90569a009c0_1))
; f : _: 'a -> Prims.bool (_: 'a -> Prims.bool)
(declare-fun x_cf2883d725a42bdebfbe280445cf5ab2_2 () Term)
; _: 'a -> bool
(declare-fun Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c (Universe) Term)
; kinding_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(387,28-388,19); use=FStar.List.Tot.Base.fst(388,8-388,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c))
  :named kinding_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(387,28-388,19); use=FStar.List.Tot.Base.fst(388,8-388,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c))
; interpretation_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(387,28-388,19); use=FStar.List.Tot.Base.fst(388,8-388,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(387,28-388,19); use=FStar.List.Tot.Base.fst(388,8-388,19)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_42e72ac337fe6335285ab90569a009c0_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c))
; binder_x_cf2883d725a42bdebfbe280445cf5ab2_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_cf2883d725a42bdebfbe280445cf5ab2_2
   (Tm_arrow_0244260e8779b73379bda9bbd7a7ad6c uu___258))
  :named binder_x_cf2883d725a42bdebfbe280445cf5ab2_2))
; uu___1 : Prims.list 'a (Prims.list 'a)
(declare-fun x_579fd04fafb69b9825fff8369eccc415_3 () Term)
; binder_x_579fd04fafb69b9825fff8369eccc415_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_579fd04fafb69b9825fff8369eccc415_3
   (Prims.list uu___258 x_42e72ac337fe6335285ab90569a009c0_1))
  :named binder_x_579fd04fafb69b9825fff8369eccc415_3))

(declare-fun Tm_refine_4b8004253e15c196f4b288e6bed6e10a (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4b8004253e15c196f4b288e6bed6e10a))
  :named refinement_kinding_Tm_refine_4b8004253e15c196f4b288e6bed6e10a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
      ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_42e72ac337fe6335285ab90569a009c0_1)
        @x1
        x_579fd04fafb69b9825fff8369eccc415_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4b8004253e15c196f4b288e6bed6e10a))
  :named refinement_interpretation_Tm_refine_4b8004253e15c196f4b288e6bed6e10a))
; haseq for Tm_refine_4b8004253e15c196f4b288e6bed6e10a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u0 @x1))))
    :qid haseqTm_refine_4b8004253e15c196f4b288e6bed6e10a))
  :named haseqTm_refine_4b8004253e15c196f4b288e6bed6e10a))
(declare-fun FStar.List.Tot.Base.partition (Universe Term Term Term) Term)


; f: (_: 'a -> bool) -> _: _: list 'a {_ << _} -> list 'a & list 'a
(declare-fun Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c (Universe) Term)
; kinding_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(387,28-394,20); use=FStar.List.Tot.Base.fst(387,18-394,20)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c))
  :named kinding_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(387,28-394,20); use=FStar.List.Tot.Base.fst(387,18-394,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c))
; interpretation_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(387,28-394,20); use=FStar.List.Tot.Base.fst(387,18-394,20)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(387,28-394,20); use=FStar.List.Tot.Base.fst(387,18-394,20)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x4 (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.Pervasives.Native.tuple2 @u1 @u1 (Prims.list @u1 @x2) (Prims.list @u1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(387,28-394,20); use=FStar.List.Tot.Base.fst(387,18-394,20)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c.2))
      ;; def=FStar.List.Tot.Base.fst(387,28-394,20); use=FStar.List.Tot.Base.fst(387,18-394,20)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c))
(declare-fun FStar.List.Tot.Base.partition@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.partition@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.partition@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.partition.1))
    :pattern ((FStar.List.Tot.Base.partition@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.partition))
  :named token_correspondence_FStar.List.Tot.Base.partition))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.partition@tok @u0)
     (Tm_arrow_e4bb469b57df5174d5435b4b91f67b8c @u0))
    :pattern ((FStar.List.Tot.Base.partition@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.partition))
  :named function_token_typing_FStar.List.Tot.Base.partition))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Tm_refine_4b8004253e15c196f4b288e6bed6e10a @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1))))
    :pattern ((FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.partition))
  :named typing_FStar.List.Tot.Base.partition))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a & Prims.list 'a)).
;   (forall (x: Prims.list 'a & Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==> (forall (b: 'a) (b: Prims.list 'a). _ == b :: b ==> b << _))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___258
         (FStar.Pervasives.Native.tuple2
          uu___258
          uu___258
          (Prims.list uu___258 x_42e72ac337fe6335285ab90569a009c0_1)
          (Prims.list uu___258 x_42e72ac337fe6335285ab90569a009c0_1))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(388,22-394,20)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(388,22-394,20)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(388,22-394,20)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(388,22-394,20)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
        (and
         ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
         (not
          ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___258
            x_42e72ac337fe6335285ab90569a009c0_1
            x_579fd04fafb69b9825fff8369eccc415_3)))
         ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
         (not
          ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___258
            x_42e72ac337fe6335285ab90569a009c0_1
            x_579fd04fafb69b9825fff8369eccc415_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(388,22-394,20)
        (not
         ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___258
           x_42e72ac337fe6335285ab90569a009c0_1
           x_579fd04fafb69b9825fff8369eccc415_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(388,22-394,20)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_42e72ac337fe6335285ab90569a009c0_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(388,22-394,20)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___258 x_42e72ac337fe6335285ab90569a009c0_1))
               ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(388,22-394,20)
               (=
                x_579fd04fafb69b9825fff8369eccc415_3
                (Prims.Cons uu___258 x_42e72ac337fe6335285ab90569a009c0_1 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(391,30-391,32)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(391,30-391,32)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(388,22-394,20); use=FStar.List.Tot.Base.fst(391,30-391,32)
                (Prims.precedes
                 uu___258
                 uu___258
                 (Prims.list uu___258 x_42e72ac337fe6335285ab90569a009c0_1)
                 (Prims.list uu___258 x_42e72ac337fe6335285ab90569a009c0_1)
                 @x2
                 x_579fd04fafb69b9825fff8369eccc415_3))))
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

; QUERY ID: (FStar.List.Tot.Base.partition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; la : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; lb : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_38ab3c47478d8be53664cc6719983213 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
      ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
      (or
       ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(401,2-403,40)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(401,2-403,40)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
       (and
        ;; def=FStar.List.Tot.Base.fst(399,13-400,17); use=FStar.List.Tot.Base.fst(399,13-400,17)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(399,13-400,17); use=FStar.List.Tot.Base.fst(399,13-400,17)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.List.Tot.Base.fst(400,18-403,40); use=FStar.List.Tot.Base.fst(400,18-403,40)
        (or
         ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(401,2-403,40)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(401,2-403,40)
          (Prims.precedes
           U_zero
           U_zero
           (Prims.list U_zero @x2)
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_b7e5de572d8603e64ece0cd9fa03750b_1))
         ;; def=FStar.List.Tot.Base.fst(400,18-403,40); use=FStar.List.Tot.Base.fst(400,18-403,40)
         (and
          ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(400,18-400,20)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(400,18-400,20)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_b7e5de572d8603e64ece0cd9fa03750b_1))
          ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(401,2-403,40)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(401,2-403,40)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
; haseq for Tm_refine_38ab3c47478d8be53664cc6719983213
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1))))
    :qid haseqTm_refine_38ab3c47478d8be53664cc6719983213))
  :named haseqTm_refine_38ab3c47478d8be53664cc6719983213))
(declare-fun FStar.List.Tot.Base.subset (Term Term Term) Term)

; _: list a -> _: _: list a {a << a \/ a === a /\ (_ << la \/ _ === la /\ _ << lb)} -> bool
(declare-fun Tm_arrow_4b0d199eda3f18184270824208bcb059 () Term)
; kinding_Tm_arrow_4b0d199eda3f18184270824208bcb059
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_4b0d199eda3f18184270824208bcb059 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_4b0d199eda3f18184270824208bcb059))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_4b0d199eda3f18184270824208bcb059)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_4b0d199eda3f18184270824208bcb059))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_4b0d199eda3f18184270824208bcb059))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_4b0d199eda3f18184270824208bcb059))
; interpretation_Tm_arrow_4b0d199eda3f18184270824208bcb059
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_4b0d199eda3f18184270824208bcb059)
     (and
      ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Prims.list U_zero @x1))
          (HasType @x3 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4b0d199eda3f18184270824208bcb059.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4b0d199eda3f18184270824208bcb059.2))
      ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(399,13-403,40)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4b0d199eda3f18184270824208bcb059.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_4b0d199eda3f18184270824208bcb059))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4b0d199eda3f18184270824208bcb059))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_4b0d199eda3f18184270824208bcb059))
(declare-fun FStar.List.Tot.Base.subset@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(400,8-400,14); use=FStar.List.Tot.Base.fst(400,8-400,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.subset@tok @x0) @x1) @x2)
     (FStar.List.Tot.Base.subset @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.subset@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.List.Tot.Base.subset))
  :named token_correspondence_FStar.List.Tot.Base.subset))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(400,8-400,14); use=FStar.List.Tot.Base.fst(400,8-400,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.List.Tot.Base.subset@tok Tm_arrow_4b0d199eda3f18184270824208bcb059))
     ;; def=FStar.List.Tot.Base.fst(400,8-400,14); use=FStar.List.Tot.Base.fst(400,8-400,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.subset@tok @x1) @x2) @x3)
        (FStar.List.Tot.Base.subset @x1 @x2 @x3))
       :pattern ((FStar.List.Tot.Base.subset @x1 @x2 @x3))
       :qid function_token_typing_FStar.List.Tot.Base.subset.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.subset@tok))
    :qid function_token_typing_FStar.List.Tot.Base.subset))
  :named function_token_typing_FStar.List.Tot.Base.subset))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(400,8-400,14); use=FStar.List.Tot.Base.fst(400,8-400,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (HasType (FStar.List.Tot.Base.subset @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.subset @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.subset))
  :named typing_FStar.List.Tot.Base.subset))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? la) /\ ~(Cons? la) ==> Prims.l_False) /\
;   (~(Nil? la) ==>
;     (forall (b: a) (b: Prims.list a).
;         la == b :: b ==>
;         FStar.List.Tot.Base.mem b lb ==> a << a \/ (b << la \/ b === la /\ lb << lb)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec subset’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(401,2-403,40)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(401,2-403,40)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(401,2-403,40)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(401,2-403,40)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(401,8-401,10)
        (and
         ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(401,8-401,10)
         (not
          ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(401,8-401,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(401,8-401,10)
         (not
          ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(401,8-401,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(401,2-403,40)
        (not
         ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(401,8-401,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(401,2-403,40)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(401,2-403,40)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(400,18-403,11); use=FStar.List.Tot.Base.fst(401,8-403,11)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))
               ;; def=FStar.List.Tot.Base.fst(403,16-403,24); use=FStar.List.Tot.Base.fst(403,16-403,24)
               (BoxBool_proj_0
                (FStar.List.Tot.Base.mem
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 @x1
                 x_b7e5de572d8603e64ece0cd9fa03750b_2)))
              ;; def=FStar.List.Tot.Base.fst(399,13-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
                (Prims.precedes
                 (U_succ U_zero)
                 (U_succ U_zero)
                 Prims.eqtype
                 Prims.eqtype
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
                (Prims.precedes
                 U_zero
                 U_zero
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 @x2
                 x_b7e5de572d8603e64ece0cd9fa03750b_1))
               ;; def=FStar.List.Tot.Base.fst(400,18-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
               (and
                ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(403,38-403,40)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(400,18-400,20); use=FStar.List.Tot.Base.fst(403,38-403,40)
                 (Prims.op_Equals_Equals_Equals
                  U_zero
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  @x2
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(401,2-403,40); use=FStar.List.Tot.Base.fst(403,38-403,40)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  x_b7e5de572d8603e64ece0cd9fa03750b_2
                  x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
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

; QUERY ID: (FStar.List.Tot.Base.subset, 1)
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
; la : Prims.list a (Prims.list a)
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
 (! ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
      ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
      (or
       ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(410,2-412,44)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(410,2-412,44)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
       (and
        ;; def=FStar.List.Tot.Base.fst(408,17-409,20); use=FStar.List.Tot.Base.fst(408,17-409,20)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(408,17-409,20); use=FStar.List.Tot.Base.fst(408,17-409,20)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(410,2-412,44)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(410,2-412,44)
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
 (! ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0))))
    :qid haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
(declare-fun FStar.List.Tot.Base.noRepeats (Term Term) Term)

; _: _: list a {a << a \/ a === a /\ _ << la} -> bool
(declare-fun Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf () Term)
; kinding_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
; interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf)
     (and
      ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(408,17-412,44)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
(declare-fun FStar.List.Tot.Base.noRepeats@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(409,8-409,17); use=FStar.List.Tot.Base.fst(409,8-409,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT FStar.List.Tot.Base.noRepeats@tok @x0) @x1)
     (FStar.List.Tot.Base.noRepeats @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.List.Tot.Base.noRepeats@tok @x0) @x1))
    :qid token_correspondence_FStar.List.Tot.Base.noRepeats))
  :named token_correspondence_FStar.List.Tot.Base.noRepeats))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(409,8-409,17); use=FStar.List.Tot.Base.fst(409,8-409,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.List.Tot.Base.noRepeats@tok Tm_arrow_2bcdb890d29fbe2d9821230f9e5a31cf))
     ;; def=FStar.List.Tot.Base.fst(409,8-409,17); use=FStar.List.Tot.Base.fst(409,8-409,17)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT FStar.List.Tot.Base.noRepeats@tok @x1) @x2)
        (FStar.List.Tot.Base.noRepeats @x1 @x2))
       :pattern ((FStar.List.Tot.Base.noRepeats @x1 @x2))
       :qid function_token_typing_FStar.List.Tot.Base.noRepeats.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.noRepeats@tok))
    :qid function_token_typing_FStar.List.Tot.Base.noRepeats))
  :named function_token_typing_FStar.List.Tot.Base.noRepeats))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(409,8-409,17); use=FStar.List.Tot.Base.fst(409,8-409,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (HasType (FStar.List.Tot.Base.noRepeats @x0 @x1) Prims.bool))
    :pattern ((FStar.List.Tot.Base.noRepeats @x0 @x1))
    :qid typing_FStar.List.Tot.Base.noRepeats))
  :named typing_FStar.List.Tot.Base.noRepeats))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? la) /\ ~(Cons? la) ==> Prims.l_False) /\
;   (~(Nil? la) ==>
;     (forall (b: a) (b: Prims.list a).
;         la == b :: b ==> Prims.op_Negation (FStar.List.Tot.Base.mem b b) ==> a << a \/ b << la))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec noRepeats’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(410,2-412,44)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(410,2-412,44)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(410,2-412,44)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(410,2-412,44)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(409,21-409,23); use=FStar.List.Tot.Base.fst(410,8-410,10)
        (and
         ;; def=FStar.List.Tot.Base.fst(409,21-409,23); use=FStar.List.Tot.Base.fst(410,8-410,10)
         (not
          ;; def=FStar.List.Tot.Base.fst(409,21-409,23); use=FStar.List.Tot.Base.fst(410,8-410,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.List.Tot.Base.fst(409,21-409,23); use=FStar.List.Tot.Base.fst(410,8-410,10)
         (not
          ;; def=FStar.List.Tot.Base.fst(409,21-409,23); use=FStar.List.Tot.Base.fst(410,8-410,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(410,2-412,44)
        (not
         ;; def=FStar.List.Tot.Base.fst(409,21-409,23); use=FStar.List.Tot.Base.fst(410,8-410,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(410,2-412,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(410,2-412,44)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(409,21-412,11); use=FStar.List.Tot.Base.fst(410,8-412,11)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))
               (not
                (BoxBool_proj_0
                 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))))
              ;; def=FStar.List.Tot.Base.fst(408,17-412,44); use=FStar.List.Tot.Base.fst(412,42-412,44)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(412,42-412,44)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(412,42-412,44)
                (Prims.precedes
                 (U_succ U_zero)
                 (U_succ U_zero)
                 Prims.eqtype
                 Prims.eqtype
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(412,42-412,44)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(410,2-412,44); use=FStar.List.Tot.Base.fst(412,42-412,44)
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

; QUERY ID: (FStar.List.Tot.Base.noRepeats, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___106 () Universe)
; a : Type (Type)
(declare-fun x_d21a08cdc86f92a3e5de89b43abf603e_1 () Term)
; binder_x_d21a08cdc86f92a3e5de89b43abf603e_1
;;; Fact-ids: 
(assert
 (! (HasType x_d21a08cdc86f92a3e5de89b43abf603e_1 (Tm_type uu___106))
  :named binder_x_d21a08cdc86f92a3e5de89b43abf603e_1))
; la : Prims.list a (Prims.list a)
(declare-fun x_7a063ab112ab899a61edf20d816d55c0_2 () Term)
; binder_x_7a063ab112ab899a61edf20d816d55c0_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_7a063ab112ab899a61edf20d816d55c0_2
   (Prims.list uu___106 x_d21a08cdc86f92a3e5de89b43abf603e_1))
  :named binder_x_7a063ab112ab899a61edf20d816d55c0_2))
(declare-fun Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(419,2-421,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6))
  :named refinement_kinding_Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(419,2-421,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(419,2-421,46)
      ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(419,2-421,46)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(419,2-421,46)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_d21a08cdc86f92a3e5de89b43abf603e_1)
        @x1
        x_7a063ab112ab899a61edf20d816d55c0_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6))
  :named refinement_interpretation_Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6))
; haseq for Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(419,2-421,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u0 @x1))))
    :qid haseqTm_refine_828d288bb33cedd1d8a30f2e6568dbc6))
  :named haseqTm_refine_828d288bb33cedd1d8a30f2e6568dbc6))
(declare-fun FStar.List.Tot.Base.no_repeats_p (Universe Term Term) Term)

; _: _: list a {_ << la} -> prop
(declare-fun Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d (Universe) Term)
; kinding_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(417,22-421,46); use=FStar.List.Tot.Base.fst(418,8-421,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d))
  :named kinding_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(417,22-421,46); use=FStar.List.Tot.Base.fst(418,8-421,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d))
; interpretation_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(417,22-421,46); use=FStar.List.Tot.Base.fst(418,8-421,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(417,22-421,46); use=FStar.List.Tot.Base.fst(418,8-421,46)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(417,22-421,46); use=FStar.List.Tot.Base.fst(418,8-421,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d))
(declare-fun FStar.List.Tot.Base.no_repeats_p@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.List.Tot.Base.no_repeats_p@tok @u0) @x1) @x2)
       (FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.List.Tot.Base.no_repeats_p@tok @u0) @x1) @x2))
      :pattern ((FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2))
      :qid token_correspondence_FStar.List.Tot.Base.no_repeats_p.1))
    :pattern ((FStar.List.Tot.Base.no_repeats_p@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.no_repeats_p))
  :named token_correspondence_FStar.List.Tot.Base.no_repeats_p))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.no_repeats_p@tok @u0)
     (Tm_arrow_88ee3d6a0a96b478ba2b01f94e94c12d @u0))
    :pattern ((FStar.List.Tot.Base.no_repeats_p@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.no_repeats_p))
  :named function_token_typing_FStar.List.Tot.Base.no_repeats_p))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_828d288bb33cedd1d8a30f2e6568dbc6 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.no_repeats_p))
  :named typing_FStar.List.Tot.Base.no_repeats_p))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.prop).
;   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? la) /\ ~(Cons? la) ==> Prims.l_False) /\
;   (~(Nil? la) ==>
;     (forall (b: a) (b: Prims.list a). la == b :: b ==> ~(FStar.List.Tot.Base.memP b b) ==> b << la))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec no_repeats_p’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.prop))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(419,2-421,46)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(419,2-421,46)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(419,2-421,46)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(419,2-421,46)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(418,24-418,26); use=FStar.List.Tot.Base.fst(419,8-419,10)
        (and
         ;; def=FStar.List.Tot.Base.fst(418,24-418,26); use=FStar.List.Tot.Base.fst(419,8-419,10)
         (not
          ;; def=FStar.List.Tot.Base.fst(418,24-418,26); use=FStar.List.Tot.Base.fst(419,8-419,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___106
            x_d21a08cdc86f92a3e5de89b43abf603e_1
            x_7a063ab112ab899a61edf20d816d55c0_2)))
         ;; def=FStar.List.Tot.Base.fst(418,24-418,26); use=FStar.List.Tot.Base.fst(419,8-419,10)
         (not
          ;; def=FStar.List.Tot.Base.fst(418,24-418,26); use=FStar.List.Tot.Base.fst(419,8-419,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___106
            x_d21a08cdc86f92a3e5de89b43abf603e_1
            x_7a063ab112ab899a61edf20d816d55c0_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(419,2-421,46)
        (not
         ;; def=FStar.List.Tot.Base.fst(418,24-418,26); use=FStar.List.Tot.Base.fst(419,8-419,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___106
           x_d21a08cdc86f92a3e5de89b43abf603e_1
           x_7a063ab112ab899a61edf20d816d55c0_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(419,2-421,46)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_d21a08cdc86f92a3e5de89b43abf603e_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(419,2-421,46)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___106 x_d21a08cdc86f92a3e5de89b43abf603e_1))
               ;; def=FStar.List.Tot.Base.fst(418,24-421,11); use=FStar.List.Tot.Base.fst(419,8-421,11)
               (=
                x_7a063ab112ab899a61edf20d816d55c0_2
                (Prims.Cons uu___106 x_d21a08cdc86f92a3e5de89b43abf603e_1 @x1 @x2))
               ;; def=FStar.List.Tot.Base.fst(421,15-421,27); use=FStar.List.Tot.Base.fst(421,15-421,27)
               (not
                ;; def=FStar.List.Tot.Base.fst(421,16-421,27); use=FStar.List.Tot.Base.fst(421,16-421,27)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(421,16-421,27); use=FStar.List.Tot.Base.fst(421,16-421,27)
                 (FStar.List.Tot.Base.memP uu___106 x_d21a08cdc86f92a3e5de89b43abf603e_1 @x1 @x2))))
              ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(421,44-421,46)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(421,44-421,46)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(419,2-421,46); use=FStar.List.Tot.Base.fst(421,44-421,46)
                (Prims.precedes
                 uu___106
                 uu___106
                 (Prims.list uu___106 x_d21a08cdc86f92a3e5de89b43abf603e_1)
                 (Prims.list uu___106 x_d21a08cdc86f92a3e5de89b43abf603e_1)
                 @x2
                 x_7a063ab112ab899a61edf20d816d55c0_2))))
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

; QUERY ID: (FStar.List.Tot.Base.no_repeats_p, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___271 () Universe)
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_1 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_1
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_1 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_1))
; b : Type (Type)
(declare-fun x_b649f74a9eb3f9f760a2a847da1ad839_2 () Term)
; binder_x_b649f74a9eb3f9f760a2a847da1ad839_2
;;; Fact-ids: 
(assert
 (! (HasType x_b649f74a9eb3f9f760a2a847da1ad839_2 (Tm_type uu___271))
  :named binder_x_b649f74a9eb3f9f760a2a847da1ad839_2))
; x : a (a)
(declare-fun x_d3faed7bbec7b3b3d41ce73e2f001f5c_3 () Term)
; binder_x_d3faed7bbec7b3b3d41ce73e2f001f5c_3
;;; Fact-ids: 
(assert
 (! (HasType x_d3faed7bbec7b3b3d41ce73e2f001f5c_3 x_9cd1733a5204f989dbb2f01d5984df93_1)
  :named binder_x_d3faed7bbec7b3b3d41ce73e2f001f5c_3))
; uu___3 : Prims.list (a & b) (Prims.list (a & b))
(declare-fun x_e7638ed16a7f95b4b8669c32cb1e3879_4 () Term)
; binder_x_e7638ed16a7f95b4b8669c32cb1e3879_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_e7638ed16a7f95b4b8669c32cb1e3879_4
   (Prims.list
    uu___271
    (FStar.Pervasives.Native.tuple2
     U_zero
     uu___271
     x_9cd1733a5204f989dbb2f01d5984df93_1
     x_b649f74a9eb3f9f760a2a847da1ad839_2)))
  :named binder_x_e7638ed16a7f95b4b8669c32cb1e3879_4))
(declare-fun Tm_refine_f067d84160862686a8c9dfb3d0359df6 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f067d84160862686a8c9dfb3d0359df6))
  :named refinement_kinding_Tm_refine_f067d84160862686a8c9dfb3d0359df6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 (FStar.Pervasives.Native.tuple2 U_zero @u2 @x3 @x5)))
      ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
      ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
      (or
       ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x3
         x_9cd1733a5204f989dbb2f01d5984df93_1))
       ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
       (and
        ;; def=FStar.List.Tot.Base.fst(429,12-430,16); use=FStar.List.Tot.Base.fst(429,12-430,16)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(429,12-430,16); use=FStar.List.Tot.Base.fst(429,12-430,16)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x3
          x_9cd1733a5204f989dbb2f01d5984df93_1))
        ;; def=FStar.List.Tot.Base.fst(430,20-432,54); use=FStar.List.Tot.Base.fst(430,20-432,54)
        (or
         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
          (Prims.precedes
           U_zero
           U_zero
           @x3
           x_9cd1733a5204f989dbb2f01d5984df93_1
           @x4
           x_d3faed7bbec7b3b3d41ce73e2f001f5c_3))
         ;; def=FStar.List.Tot.Base.fst(430,20-432,54); use=FStar.List.Tot.Base.fst(430,20-432,54)
         (and
          ;; def=FStar.List.Tot.Base.fst(430,20-430,21); use=FStar.List.Tot.Base.fst(430,20-430,21)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(430,20-430,21); use=FStar.List.Tot.Base.fst(430,20-430,21)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x3
            x_9cd1733a5204f989dbb2f01d5984df93_1
            @x4
            x_d3faed7bbec7b3b3d41ce73e2f001f5c_3))
          ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
           (Prims.precedes
            @u2
            @u2
            (Prims.list @u2 (FStar.Pervasives.Native.tuple2 U_zero @u2 @x3 @x5))
            (Prims.list
             @u2
             (FStar.Pervasives.Native.tuple2
              U_zero
              @u2
              x_9cd1733a5204f989dbb2f01d5984df93_1
              x_b649f74a9eb3f9f760a2a847da1ad839_2))
            @x1
            x_e7638ed16a7f95b4b8669c32cb1e3879_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f067d84160862686a8c9dfb3d0359df6))
  :named refinement_interpretation_Tm_refine_f067d84160862686a8c9dfb3d0359df6))
; haseq for Tm_refine_f067d84160862686a8c9dfb3d0359df6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x3)))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f067d84160862686a8c9dfb3d0359df6))
  :named haseqTm_refine_f067d84160862686a8c9dfb3d0359df6))
(declare-fun FStar.List.Tot.Base.assoc (Universe Term Term Term Term) Term)

; _: a -> _: _: list (a & b) {a << a \/ a === a /\ (_ << x \/ _ === x /\ _ << _)} -> option b
(declare-fun Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 (Universe) Term)
; kinding_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4))
  :named kinding_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4))
; interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 @x2)
          (HasType @x5 (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u1 @x2 @x4 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (FStar.Pervasives.Native.option @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4.2))
      ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Prims.eqtype) (HasType @x3 (Tm_type @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4.3))
      ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(429,12-432,54)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x2 Prims.eqtype) (HasType @x3 (Tm_type @u1)) (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4))
(declare-fun FStar.List.Tot.Base.assoc@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(430,8-430,13); use=FStar.List.Tot.Base.fst(430,8-430,13)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(430,8-430,13); use=FStar.List.Tot.Base.fst(430,8-430,13)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.assoc@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.List.Tot.Base.assoc @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.assoc@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.List.Tot.Base.assoc @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.List.Tot.Base.assoc.1))
    :pattern ((FStar.List.Tot.Base.assoc@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.assoc))
  :named token_correspondence_FStar.List.Tot.Base.assoc))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(430,8-430,13); use=FStar.List.Tot.Base.fst(430,8-430,13)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.assoc@tok @u0) (Tm_arrow_09538b0ebdf49cd948a1ebcec0edbdb4 @u0))
    :pattern ((FStar.List.Tot.Base.assoc@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.assoc))
  :named function_token_typing_FStar.List.Tot.Base.assoc))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(430,8-430,13); use=FStar.List.Tot.Base.fst(430,8-430,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_f067d84160862686a8c9dfb3d0359df6 @u0 @x1 @x3 @x2)))
     (HasType
      (FStar.List.Tot.Base.assoc @u0 @x1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.option @u0 @x2)))
    :pattern ((FStar.List.Tot.Base.assoc @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.List.Tot.Base.assoc))
  :named typing_FStar.List.Tot.Base.assoc))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option b)).
;   (forall (x: FStar.Pervasives.Native.option b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: a) (b: b) (b: Prims.list (a & b)).
;         _ == (b, b) :: b ==>
;         (forall (k: Prims.pure_post (FStar.Pervasives.Native.option b)).
;             (forall (x: FStar.Pervasives.Native.option b). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(x = b = true) ==>
;             (forall (b: Prims.bool). x = b == b ==> a << a \/ (x << x \/ b << _)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec assoc’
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
       (HasType
        @x0
        (Prims.pure_post
         uu___271
         (FStar.Pervasives.Native.option uu___271 x_b649f74a9eb3f9f760a2a847da1ad839_2)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(430,24-432,54)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(430,24-432,54)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(430,24-432,54)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(430,24-432,54)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
        (and
         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
         (not
          ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___271
            (FStar.Pervasives.Native.tuple2
             U_zero
             uu___271
             x_9cd1733a5204f989dbb2f01d5984df93_1
             x_b649f74a9eb3f9f760a2a847da1ad839_2)
            x_e7638ed16a7f95b4b8669c32cb1e3879_4)))
         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
         (not
          ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___271
            (FStar.Pervasives.Native.tuple2
             U_zero
             uu___271
             x_9cd1733a5204f989dbb2f01d5984df93_1
             x_b649f74a9eb3f9f760a2a847da1ad839_2)
            x_e7638ed16a7f95b4b8669c32cb1e3879_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(430,24-432,54)
        (not
         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___271
           (FStar.Pervasives.Native.tuple2
            U_zero
            uu___271
            x_9cd1733a5204f989dbb2f01d5984df93_1
            x_b649f74a9eb3f9f760a2a847da1ad839_2)
           x_e7638ed16a7f95b4b8669c32cb1e3879_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(430,24-432,54)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(430,24-432,54)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_b649f74a9eb3f9f760a2a847da1ad839_2)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(430,24-432,54)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.list
                    uu___271
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___271
                     x_9cd1733a5204f989dbb2f01d5984df93_1
                     x_b649f74a9eb3f9f760a2a847da1ad839_2)))
                  ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(430,24-432,54)
                  (=
                   x_e7638ed16a7f95b4b8669c32cb1e3879_4
                   (Prims.Cons
                    uu___271
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___271
                     x_9cd1733a5204f989dbb2f01d5984df93_1
                     x_b649f74a9eb3f9f760a2a847da1ad839_2)
                    (FStar.Pervasives.Native.Mktuple2
                     U_zero
                     uu___271
                     x_9cd1733a5204f989dbb2f01d5984df93_1
                     x_b649f74a9eb3f9f760a2a847da1ad839_2
                     @x1
                     @x2)
                    @x3)))
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType
                      @x4
                      (Prims.pure_post
                       uu___271
                       (FStar.Pervasives.Native.option uu___271 x_b649f74a9eb3f9f760a2a847da1ad839_2)))
                     ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(430,24-432,54)
                     (forall ((@x5 Term))
                      (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(430,24-432,54)
                       (Valid
                        ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(430,24-432,54)
                        (ApplyTT @x4 @x5))
                       :pattern ((ApplyTT @x4 @x5))
                       :qid @query.6))
                     ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(430,24-432,54)
                     (not
                      ;; def=FStar.List.Tot.Base.fst(432,22-432,26); use=FStar.List.Tot.Base.fst(432,22-432,26)
                      (=
                       (Prims.op_Equality
                        x_9cd1733a5204f989dbb2f01d5984df93_1
                        x_d3faed7bbec7b3b3d41ce73e2f001f5c_3
                        @x1)
                       (BoxBool true))))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(430,24-432,54)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.bool)
                        ;; def=FStar.List.Tot.Base.fst(432,22-432,54); use=FStar.List.Tot.Base.fst(432,22-432,54)
                        (=
                         (Prims.op_Equality
                          x_9cd1733a5204f989dbb2f01d5984df93_1
                          x_d3faed7bbec7b3b3d41ce73e2f001f5c_3
                          @x1)
                         @x5))
                       ;; def=FStar.List.Tot.Base.fst(429,12-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                       (or
                        label_2
                        ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                        (Valid
                         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                         (Prims.precedes
                          (U_succ U_zero)
                          (U_succ U_zero)
                          Prims.eqtype
                          Prims.eqtype
                          x_9cd1733a5204f989dbb2f01d5984df93_1
                          x_9cd1733a5204f989dbb2f01d5984df93_1))
                        ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                        (Valid
                         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                         (Prims.precedes
                          U_zero
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_1
                          x_9cd1733a5204f989dbb2f01d5984df93_1
                          x_d3faed7bbec7b3b3d41ce73e2f001f5c_3
                          x_d3faed7bbec7b3b3d41ce73e2f001f5c_3))
                        ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                        (Valid
                         ;; def=FStar.List.Tot.Base.fst(430,24-432,54); use=FStar.List.Tot.Base.fst(432,52-432,54)
                         (Prims.precedes
                          uu___271
                          uu___271
                          (Prims.list
                           uu___271
                           (FStar.Pervasives.Native.tuple2
                            U_zero
                            uu___271
                            x_9cd1733a5204f989dbb2f01d5984df93_1
                            x_b649f74a9eb3f9f760a2a847da1ad839_2))
                          (Prims.list
                           uu___271
                           (FStar.Pervasives.Native.tuple2
                            U_zero
                            uu___271
                            x_9cd1733a5204f989dbb2f01d5984df93_1
                            x_b649f74a9eb3f9f760a2a847da1ad839_2))
                          @x3
                          x_e7638ed16a7f95b4b8669c32cb1e3879_4))))
                      :qid @query.7)))
                   :qid @query.5)))
                :qid @query.4)))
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

; QUERY ID: (FStar.List.Tot.Base.assoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___292 () Universe)
; universe local constant
(declare-fun uu___291 () Universe)
; 'a : Type (Type)
(declare-fun x_3d55b001441b868d4283c29b0b5cbcd3_2 () Term)
; binder_x_3d55b001441b868d4283c29b0b5cbcd3_2
;;; Fact-ids: 
(assert
 (! (HasType x_3d55b001441b868d4283c29b0b5cbcd3_2 (Tm_type uu___292))
  :named binder_x_3d55b001441b868d4283c29b0b5cbcd3_2))
; 'b : Type (Type)
(declare-fun x_a1b87df1469632c6687b86cf5adf4f1d_3 () Term)
; binder_x_a1b87df1469632c6687b86cf5adf4f1d_3
;;; Fact-ids: 
(assert
 (! (HasType x_a1b87df1469632c6687b86cf5adf4f1d_3 (Tm_type uu___291))
  :named binder_x_a1b87df1469632c6687b86cf5adf4f1d_3))
; l : Prims.list ('a & 'b) (Prims.list ('a & 'b))
(declare-fun x_08005ec6794ae6e86ac1473345ad137a_4 () Term)
; binder_x_08005ec6794ae6e86ac1473345ad137a_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_08005ec6794ae6e86ac1473345ad137a_4
   (Prims.list
    (U_max uu___291 uu___292)
    (FStar.Pervasives.Native.tuple2
     uu___292
     uu___291
     x_3d55b001441b868d4283c29b0b5cbcd3_2
     x_a1b87df1469632c6687b86cf5adf4f1d_3)))
  :named binder_x_08005ec6794ae6e86ac1473345ad137a_4))
(declare-fun Tm_refine_4387fa6a7498463b77a335ab0578957a (Universe Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(438,18-442,26)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_4387fa6a7498463b77a335ab0578957a @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_4387fa6a7498463b77a335ab0578957a @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_4387fa6a7498463b77a335ab0578957a))
  :named refinement_kinding_Tm_refine_4387fa6a7498463b77a335ab0578957a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(438,18-442,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4387fa6a7498463b77a335ab0578957a @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u3 @u2 @x4 @x5)))
      ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(438,18-442,26)
      ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(438,18-442,26)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(438,18-442,26)
       (Prims.precedes
        (U_max @u2 @u3)
        (U_max @u2 @u3)
        (Prims.list (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u3 @u2 @x4 @x5))
        (Prims.list
         (U_max @u2 @u3)
         (FStar.Pervasives.Native.tuple2
          @u3
          @u2
          x_3d55b001441b868d4283c29b0b5cbcd3_2
          x_a1b87df1469632c6687b86cf5adf4f1d_3))
        @x1
        x_08005ec6794ae6e86ac1473345ad137a_4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4387fa6a7498463b77a335ab0578957a @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4387fa6a7498463b77a335ab0578957a))
  :named refinement_interpretation_Tm_refine_4387fa6a7498463b77a335ab0578957a))
; haseq for Tm_refine_4387fa6a7498463b77a335ab0578957a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(438,18-442,26)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_4387fa6a7498463b77a335ab0578957a @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Prims.list (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u1 @u0 @x2 @x3)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_4387fa6a7498463b77a335ab0578957a @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_4387fa6a7498463b77a335ab0578957a))
  :named haseqTm_refine_4387fa6a7498463b77a335ab0578957a))
(declare-fun FStar.List.Tot.Base.split (Universe Universe Term Term Term) Term)

; _: _: list ('a & 'b) {_ << l} -> list 'a & list 'b
(declare-fun Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 (Universe Universe) Term)
; kinding_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(437,33-442,26); use=FStar.List.Tot.Base.fst(438,8-442,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72))
  :named kinding_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(437,33-442,26); use=FStar.List.Tot.Base.fst(438,8-442,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72))
; interpretation_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(437,33-442,26); use=FStar.List.Tot.Base.fst(438,8-442,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(437,33-442,26); use=FStar.List.Tot.Base.fst(438,8-442,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_refine_4387fa6a7498463b77a335ab0578957a @u2 @u1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (FStar.Pervasives.Native.tuple2 @u1 @u2 (Prims.list @u1 @x3) (Prims.list @u2 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(437,33-442,26); use=FStar.List.Tot.Base.fst(438,8-442,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72.2))
      ;; def=FStar.List.Tot.Base.fst(437,33-442,26); use=FStar.List.Tot.Base.fst(438,8-442,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72))
(declare-fun FStar.List.Tot.Base.split@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(438,8-438,13); use=FStar.List.Tot.Base.fst(438,8-438,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(438,8-438,13); use=FStar.List.Tot.Base.fst(438,8-438,13)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.split@tok @u0 @u1) @x2) @x3) @x4)
       (FStar.List.Tot.Base.split @u0 @u1 @x2 @x3 @x4))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.split@tok @u0 @u1) @x2) @x3) @x4))
      :pattern ((FStar.List.Tot.Base.split @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.List.Tot.Base.split.1))
    :pattern ((FStar.List.Tot.Base.split@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.split))
  :named token_correspondence_FStar.List.Tot.Base.split))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(438,8-438,13); use=FStar.List.Tot.Base.fst(438,8-438,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.split@tok @u0 @u1)
     (Tm_arrow_865dd32e2fc61a84de2e9f8309f27a72 @u0 @u1))
    :pattern ((FStar.List.Tot.Base.split@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.split))
  :named function_token_typing_FStar.List.Tot.Base.split))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(438,8-438,13); use=FStar.List.Tot.Base.fst(438,8-438,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_refine_4387fa6a7498463b77a335ab0578957a @u1 @u0 @x2 @x3)))
     (HasType
      (FStar.List.Tot.Base.split @u0 @u1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.tuple2 @u0 @u1 (Prims.list @u0 @x2) (Prims.list @u1 @x3))))
    :pattern ((FStar.List.Tot.Base.split @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.List.Tot.Base.split))
  :named typing_FStar.List.Tot.Base.split))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a & Prims.list 'b)).
;   (forall (x: Prims.list 'a & Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: 'a) (b: 'b) (b: Prims.list ('a & 'b)). l == (b, b) :: b ==> b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec split’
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
       (HasType
        @x0
        (Prims.pure_post
         (U_max uu___291 uu___292)
         (FStar.Pervasives.Native.tuple2
          uu___292
          uu___291
          (Prims.list uu___292 x_3d55b001441b868d4283c29b0b5cbcd3_2)
          (Prims.list uu___291 x_a1b87df1469632c6687b86cf5adf4f1d_3))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(438,18-442,26)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(438,18-442,26)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(438,18-442,26)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(438,18-442,26)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(438,14-438,15); use=FStar.List.Tot.Base.fst(438,24-438,25)
        (and
         ;; def=FStar.List.Tot.Base.fst(438,14-438,15); use=FStar.List.Tot.Base.fst(438,24-438,25)
         (not
          ;; def=FStar.List.Tot.Base.fst(438,14-438,15); use=FStar.List.Tot.Base.fst(438,24-438,25)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            (U_max uu___291 uu___292)
            (FStar.Pervasives.Native.tuple2
             uu___292
             uu___291
             x_3d55b001441b868d4283c29b0b5cbcd3_2
             x_a1b87df1469632c6687b86cf5adf4f1d_3)
            x_08005ec6794ae6e86ac1473345ad137a_4)))
         ;; def=FStar.List.Tot.Base.fst(438,14-438,15); use=FStar.List.Tot.Base.fst(438,24-438,25)
         (not
          ;; def=FStar.List.Tot.Base.fst(438,14-438,15); use=FStar.List.Tot.Base.fst(438,24-438,25)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            (U_max uu___291 uu___292)
            (FStar.Pervasives.Native.tuple2
             uu___292
             uu___291
             x_3d55b001441b868d4283c29b0b5cbcd3_2
             x_a1b87df1469632c6687b86cf5adf4f1d_3)
            x_08005ec6794ae6e86ac1473345ad137a_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(438,18-442,26)
        (not
         ;; def=FStar.List.Tot.Base.fst(438,14-438,15); use=FStar.List.Tot.Base.fst(438,24-438,25)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           (U_max uu___291 uu___292)
           (FStar.Pervasives.Native.tuple2
            uu___292
            uu___291
            x_3d55b001441b868d4283c29b0b5cbcd3_2
            x_a1b87df1469632c6687b86cf5adf4f1d_3)
           x_08005ec6794ae6e86ac1473345ad137a_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(438,18-442,26)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_3d55b001441b868d4283c29b0b5cbcd3_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(438,18-442,26)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_a1b87df1469632c6687b86cf5adf4f1d_3)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(438,18-442,26)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.list
                    (U_max uu___291 uu___292)
                    (FStar.Pervasives.Native.tuple2
                     uu___292
                     uu___291
                     x_3d55b001441b868d4283c29b0b5cbcd3_2
                     x_a1b87df1469632c6687b86cf5adf4f1d_3)))
                  ;; def=FStar.List.Tot.Base.fst(438,14-440,19); use=FStar.List.Tot.Base.fst(438,24-440,19)
                  (=
                   x_08005ec6794ae6e86ac1473345ad137a_4
                   (Prims.Cons
                    (U_max uu___291 uu___292)
                    (FStar.Pervasives.Native.tuple2
                     uu___292
                     uu___291
                     x_3d55b001441b868d4283c29b0b5cbcd3_2
                     x_a1b87df1469632c6687b86cf5adf4f1d_3)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___292
                     uu___291
                     x_3d55b001441b868d4283c29b0b5cbcd3_2
                     x_a1b87df1469632c6687b86cf5adf4f1d_3
                     @x1
                     @x2)
                    @x3)))
                 ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(441,29-441,31)
                 (or
                  label_2
                  ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(441,29-441,31)
                  (Valid
                   ;; def=FStar.List.Tot.Base.fst(438,18-442,26); use=FStar.List.Tot.Base.fst(441,29-441,31)
                   (Prims.precedes
                    (U_max uu___291 uu___292)
                    (U_max uu___291 uu___292)
                    (Prims.list
                     (U_max uu___291 uu___292)
                     (FStar.Pervasives.Native.tuple2
                      uu___292
                      uu___291
                      x_3d55b001441b868d4283c29b0b5cbcd3_2
                      x_a1b87df1469632c6687b86cf5adf4f1d_3))
                    (Prims.list
                     (U_max uu___291 uu___292)
                     (FStar.Pervasives.Native.tuple2
                      uu___292
                      uu___291
                      x_3d55b001441b868d4283c29b0b5cbcd3_2
                      x_a1b87df1469632c6687b86cf5adf4f1d_3))
                    @x3
                    x_08005ec6794ae6e86ac1473345ad137a_4))))
                :qid @query.4)))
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

; QUERY ID: (FStar.List.Tot.Base.split, 1)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___393 () Universe)
; universe local constant
(declare-fun uu___392 () Universe)
; universe local constant
(declare-fun uu___391 () Universe)
; 'a : Type (Type)
(declare-fun x_65543d6569989126712a01fe3ff71bb3_3 () Term)
; binder_x_65543d6569989126712a01fe3ff71bb3_3
;;; Fact-ids: 
(assert
 (! (HasType x_65543d6569989126712a01fe3ff71bb3_3 (Tm_type uu___393))
  :named binder_x_65543d6569989126712a01fe3ff71bb3_3))
; 'b : Type (Type)
(declare-fun x_961eeacf6317084166036b34cc722b4c_4 () Term)
; binder_x_961eeacf6317084166036b34cc722b4c_4
;;; Fact-ids: 
(assert
 (! (HasType x_961eeacf6317084166036b34cc722b4c_4 (Tm_type uu___392))
  :named binder_x_961eeacf6317084166036b34cc722b4c_4))
; 'c : Type (Type)
(declare-fun x_adee218b51107d41c7bacc0b0eb49425_5 () Term)
; binder_x_adee218b51107d41c7bacc0b0eb49425_5
;;; Fact-ids: 
(assert
 (! (HasType x_adee218b51107d41c7bacc0b0eb49425_5 (Tm_type uu___391))
  :named binder_x_adee218b51107d41c7bacc0b0eb49425_5))
; l : Prims.list ('a & 'b & 'c) (Prims.list ('a & 'b & 'c))
(declare-fun x_47fef30a61d1a47af764f6b897975486_6 () Term)
; binder_x_47fef30a61d1a47af764f6b897975486_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_47fef30a61d1a47af764f6b897975486_6
   (Prims.list
    (U_max (U_max uu___391 uu___393) uu___392)
    (FStar.Pervasives.Native.tuple3
     uu___393
     uu___392
     uu___391
     x_65543d6569989126712a01fe3ff71bb3_3
     x_961eeacf6317084166036b34cc722b4c_4
     x_adee218b51107d41c7bacc0b0eb49425_5)))
  :named binder_x_47fef30a61d1a47af764f6b897975486_6))
(declare-fun
 Tm_refine_c6c607027864a1a5797fb2d4b3730871
 (Universe Universe Universe Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(453,19-457,35)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u0 @u1 @u2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 @u2) @u1)))
    :pattern
     ((HasType
       (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
    :qid refinement_kinding_Tm_refine_c6c607027864a1a5797fb2d4b3730871))
  :named refinement_kinding_Tm_refine_c6c607027864a1a5797fb2d4b3730871))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(453,19-457,35)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        (U_max (U_max @u2 @u4) @u3)
        (FStar.Pervasives.Native.tuple3 @u4 @u3 @u2 @x5 @x6 @x7)))
      ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(453,19-457,35)
      ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(453,19-457,35)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(453,19-457,35)
       (Prims.precedes
        (U_max (U_max @u2 @u4) @u3)
        (U_max (U_max @u2 @u4) @u3)
        (Prims.list
         (U_max (U_max @u2 @u4) @u3)
         (FStar.Pervasives.Native.tuple3 @u4 @u3 @u2 @x5 @x6 @x7))
        (Prims.list
         (U_max (U_max @u2 @u4) @u3)
         (FStar.Pervasives.Native.tuple3
          @u4
          @u3
          @u2
          x_65543d6569989126712a01fe3ff71bb3_3
          x_961eeacf6317084166036b34cc722b4c_4
          x_adee218b51107d41c7bacc0b0eb49425_5))
        @x1
        x_47fef30a61d1a47af764f6b897975486_6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_c6c607027864a1a5797fb2d4b3730871))
  :named refinement_interpretation_Tm_refine_c6c607027864a1a5797fb2d4b3730871))
; haseq for Tm_refine_c6c607027864a1a5797fb2d4b3730871
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(453,19-457,35)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 @u2) @u1)
       (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u0 @u1 @u2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 @u2) @u1)
       (Prims.list
        (U_max (U_max @u0 @u2) @u1)
        (FStar.Pervasives.Native.tuple3 @u2 @u1 @u0 @x3 @x4 @x5)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 @u2) @u1)
        (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u0 @u1 @u2 @x3 @x4 @x5))))
    :qid haseqTm_refine_c6c607027864a1a5797fb2d4b3730871))
  :named haseqTm_refine_c6c607027864a1a5797fb2d4b3730871))
(declare-fun FStar.List.Tot.Base.unzip3 (Universe Universe Universe Term Term Term Term) Term)

; _: _: list ('a & 'b & 'c) {_ << l} -> list 'a & list 'b & list 'c
(declare-fun Tm_arrow_9e82c5a0e0bca57b103576dec1318cba (Universe Universe Universe) Term)
; kinding_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba))
  :named kinding_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u2 @u3 @u4)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba))
; interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u1 @u2 @u3))
     (and
      ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u3 @u2 @u1 @x4 @x5 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)
          (FStar.Pervasives.Native.tuple3
           @u1
           @u2
           @u3
           (Prims.list @u1 @x4)
           (Prims.list @u2 @x5)
           (Prims.list @u3 @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba.2))
      ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba.3))
      ;; def=FStar.List.Tot.Base.fst(452,39-457,35); use=FStar.List.Tot.Base.fst(453,8-457,35)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u1 @u2 @u3)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_9e82c5a0e0bca57b103576dec1318cba))
(declare-fun FStar.List.Tot.Base.unzip3@tok (Universe Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(453,8-453,14); use=FStar.List.Tot.Base.fst(453,8-453,14)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(453,8-453,14); use=FStar.List.Tot.Base.fst(453,8-453,14)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.unzip3@tok @u0 @u1 @u2) @x3) @x4) @x5)
        @x6)
       (FStar.List.Tot.Base.unzip3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.unzip3@tok @u0 @u1 @u2) @x3) @x4) @x5)
         @x6))
      :pattern ((FStar.List.Tot.Base.unzip3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.List.Tot.Base.unzip3.1))
    :pattern ((FStar.List.Tot.Base.unzip3@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.List.Tot.Base.unzip3))
  :named token_correspondence_FStar.List.Tot.Base.unzip3))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(453,8-453,14); use=FStar.List.Tot.Base.fst(453,8-453,14)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.List.Tot.Base.unzip3@tok @u0 @u1 @u2)
     (Tm_arrow_9e82c5a0e0bca57b103576dec1318cba @u0 @u1 @u2))
    :pattern ((FStar.List.Tot.Base.unzip3@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.List.Tot.Base.unzip3))
  :named function_token_typing_FStar.List.Tot.Base.unzip3))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(453,8-453,14); use=FStar.List.Tot.Base.fst(453,8-453,14)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_refine_c6c607027864a1a5797fb2d4b3730871 @u2 @u1 @u0 @x3 @x4 @x5)))
     (HasType
      (FStar.List.Tot.Base.unzip3 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple3
       @u0
       @u1
       @u2
       (Prims.list @u0 @x3)
       (Prims.list @u1 @x4)
       (Prims.list @u2 @x5))))
    :pattern ((FStar.List.Tot.Base.unzip3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.List.Tot.Base.unzip3))
  :named typing_FStar.List.Tot.Base.unzip3))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a & Prims.list 'b & Prims.list 'c)).
;   (forall (x: Prims.list 'a & Prims.list 'b & Prims.list 'c). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: 'b) (b: 'c) (b: Prims.list ('a & 'b & 'c)). l == (b, b, b) :: b ==> b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec unzip3’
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
       (HasType
        @x0
        (Prims.pure_post
         (U_max (U_max uu___391 uu___393) uu___392)
         (FStar.Pervasives.Native.tuple3
          uu___393
          uu___392
          uu___391
          (Prims.list uu___393 x_65543d6569989126712a01fe3ff71bb3_3)
          (Prims.list uu___392 x_961eeacf6317084166036b34cc722b4c_4)
          (Prims.list uu___391 x_adee218b51107d41c7bacc0b0eb49425_5))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(453,19-457,35)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(453,19-457,35)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(453,19-457,35)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(453,19-457,35)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(453,15-453,16); use=FStar.List.Tot.Base.fst(453,25-453,26)
        (and
         ;; def=FStar.List.Tot.Base.fst(453,15-453,16); use=FStar.List.Tot.Base.fst(453,25-453,26)
         (not
          ;; def=FStar.List.Tot.Base.fst(453,15-453,16); use=FStar.List.Tot.Base.fst(453,25-453,26)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            (U_max (U_max uu___391 uu___393) uu___392)
            (FStar.Pervasives.Native.tuple3
             uu___393
             uu___392
             uu___391
             x_65543d6569989126712a01fe3ff71bb3_3
             x_961eeacf6317084166036b34cc722b4c_4
             x_adee218b51107d41c7bacc0b0eb49425_5)
            x_47fef30a61d1a47af764f6b897975486_6)))
         ;; def=FStar.List.Tot.Base.fst(453,15-453,16); use=FStar.List.Tot.Base.fst(453,25-453,26)
         (not
          ;; def=FStar.List.Tot.Base.fst(453,15-453,16); use=FStar.List.Tot.Base.fst(453,25-453,26)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            (U_max (U_max uu___391 uu___393) uu___392)
            (FStar.Pervasives.Native.tuple3
             uu___393
             uu___392
             uu___391
             x_65543d6569989126712a01fe3ff71bb3_3
             x_961eeacf6317084166036b34cc722b4c_4
             x_adee218b51107d41c7bacc0b0eb49425_5)
            x_47fef30a61d1a47af764f6b897975486_6))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(453,19-457,35)
        (not
         ;; def=FStar.List.Tot.Base.fst(453,15-453,16); use=FStar.List.Tot.Base.fst(453,25-453,26)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           (U_max (U_max uu___391 uu___393) uu___392)
           (FStar.Pervasives.Native.tuple3
            uu___393
            uu___392
            uu___391
            x_65543d6569989126712a01fe3ff71bb3_3
            x_961eeacf6317084166036b34cc722b4c_4
            x_adee218b51107d41c7bacc0b0eb49425_5)
           x_47fef30a61d1a47af764f6b897975486_6)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(453,19-457,35)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_65543d6569989126712a01fe3ff71bb3_3)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(453,19-457,35)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_961eeacf6317084166036b34cc722b4c_4)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(453,19-457,35)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_adee218b51107d41c7bacc0b0eb49425_5)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(453,19-457,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType
                      @x4
                      (Prims.list
                       (U_max (U_max uu___391 uu___393) uu___392)
                       (FStar.Pervasives.Native.tuple3
                        uu___393
                        uu___392
                        uu___391
                        x_65543d6569989126712a01fe3ff71bb3_3
                        x_961eeacf6317084166036b34cc722b4c_4
                        x_adee218b51107d41c7bacc0b0eb49425_5)))
                     ;; def=FStar.List.Tot.Base.fst(453,15-455,23); use=FStar.List.Tot.Base.fst(453,25-455,23)
                     (=
                      x_47fef30a61d1a47af764f6b897975486_6
                      (Prims.Cons
                       (U_max (U_max uu___391 uu___393) uu___392)
                       (FStar.Pervasives.Native.tuple3
                        uu___393
                        uu___392
                        uu___391
                        x_65543d6569989126712a01fe3ff71bb3_3
                        x_961eeacf6317084166036b34cc722b4c_4
                        x_adee218b51107d41c7bacc0b0eb49425_5)
                       (FStar.Pervasives.Native.Mktuple3
                        uu___393
                        uu___392
                        uu___391
                        x_65543d6569989126712a01fe3ff71bb3_3
                        x_961eeacf6317084166036b34cc722b4c_4
                        x_adee218b51107d41c7bacc0b0eb49425_5
                        @x1
                        @x2
                        @x3)
                       @x4)))
                    ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(456,34-456,36)
                    (or
                     label_2
                     ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(456,34-456,36)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(453,19-457,35); use=FStar.List.Tot.Base.fst(456,34-456,36)
                      (Prims.precedes
                       (U_max (U_max uu___391 uu___393) uu___392)
                       (U_max (U_max uu___391 uu___393) uu___392)
                       (Prims.list
                        (U_max (U_max uu___391 uu___393) uu___392)
                        (FStar.Pervasives.Native.tuple3
                         uu___393
                         uu___392
                         uu___391
                         x_65543d6569989126712a01fe3ff71bb3_3
                         x_961eeacf6317084166036b34cc722b4c_4
                         x_adee218b51107d41c7bacc0b0eb49425_5))
                       (Prims.list
                        (U_max (U_max uu___391 uu___393) uu___392)
                        (FStar.Pervasives.Native.tuple3
                         uu___393
                         uu___392
                         uu___391
                         x_65543d6569989126712a01fe3ff71bb3_3
                         x_961eeacf6317084166036b34cc722b4c_4
                         x_adee218b51107d41c7bacc0b0eb49425_5))
                       @x4
                       x_47fef30a61d1a47af764f6b897975486_6))))
                   :qid @query.5)))
                :qid @query.4)))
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

; QUERY ID: (FStar.List.Tot.Base.unzip3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
(declare-fun uu___323 () Universe)
; a : Type (Type)
(declare-fun x_db5744261ab0695bf5fbb95e51242ab2_1 () Term)
; binder_x_db5744261ab0695bf5fbb95e51242ab2_1
;;; Fact-ids: 
(assert
 (! (HasType x_db5744261ab0695bf5fbb95e51242ab2_1 (Tm_type uu___323))
  :named binder_x_db5744261ab0695bf5fbb95e51242ab2_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_2ea0f6243b207b81458a9a6decd6fcf8_3 () Term)
; binder_x_2ea0f6243b207b81458a9a6decd6fcf8_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_2ea0f6243b207b81458a9a6decd6fcf8_3
   (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1))
  :named binder_x_2ea0f6243b207b81458a9a6decd6fcf8_3))
(declare-fun Tm_refine_d7cde1495091e265a9726aa183b2af7a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(464,27-469,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d7cde1495091e265a9726aa183b2af7a))
  :named refinement_kinding_Tm_refine_d7cde1495091e265a9726aa183b2af7a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(464,27-469,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(464,27-469,61)
      ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(464,27-469,61)
      (or
       ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(465,2-469,61)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(465,2-469,61)
        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
       ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(464,27-469,61)
       (and
        ;; def=FStar.List.Tot.Base.fst(464,27-464,28); use=FStar.List.Tot.Base.fst(464,27-464,28)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(464,27-464,28); use=FStar.List.Tot.Base.fst(464,27-464,28)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          @x3
          x_bb4e1c9af0265270f8e7a5f250f730e2_2))
        ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(465,2-469,61)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(465,2-469,61)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x4)
          (Prims.list @u2 x_db5744261ab0695bf5fbb95e51242ab2_1)
          @x1
          x_2ea0f6243b207b81458a9a6decd6fcf8_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d7cde1495091e265a9726aa183b2af7a))
  :named refinement_interpretation_Tm_refine_d7cde1495091e265a9726aa183b2af7a))
; haseq for Tm_refine_d7cde1495091e265a9726aa183b2af7a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(464,27-469,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u0 @x1 @x2))))
    :qid haseqTm_refine_d7cde1495091e265a9726aa183b2af7a))
  :named haseqTm_refine_d7cde1495091e265a9726aa183b2af7a))
(declare-fun FStar.List.Tot.Base.splitAt (Universe Term Term Term) Term)

; n: nat -> l: list a {n << n \/ n === n /\ l << l} -> list a & list a
(declare-fun Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 (Universe) Term)
; kinding_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,20-469,61); use=FStar.List.Tot.Base.fst(464,20-469,61)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21))
  :named kinding_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,20-469,61); use=FStar.List.Tot.Base.fst(464,20-469,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21))
; interpretation_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,20-469,61); use=FStar.List.Tot.Base.fst(464,20-469,61)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(464,20-469,61); use=FStar.List.Tot.Base.fst(464,20-469,61)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.nat)
          (HasType @x4 (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u1 @x3 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.Pervasives.Native.tuple2 @u1 @u1 (Prims.list @u1 @x2) (Prims.list @u1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(464,20-469,61); use=FStar.List.Tot.Base.fst(464,20-469,61)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21.2))
      ;; def=FStar.List.Tot.Base.fst(464,20-469,61); use=FStar.List.Tot.Base.fst(464,20-469,61)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21))
(declare-fun FStar.List.Tot.Base.splitAt@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.splitAt@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.splitAt@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.splitAt.1))
    :pattern ((FStar.List.Tot.Base.splitAt@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.splitAt))
  :named token_correspondence_FStar.List.Tot.Base.splitAt))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.splitAt@tok @u0) (Tm_arrow_5ebfc9ae5003e693294ce35c2b168c21 @u0))
    :pattern ((FStar.List.Tot.Base.splitAt@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.splitAt))
  :named function_token_typing_FStar.List.Tot.Base.splitAt))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_d7cde1495091e265a9726aa183b2af7a @u0 @x2 @x1)))
     (HasType
      (FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1))))
    :pattern ((FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.splitAt))
  :named typing_FStar.List.Tot.Base.splitAt))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list a & Prims.list a)).
;   (forall (x: Prims.list a & Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(n = 0 = true) ==>
;   (forall (b: Prims.bool).
;       n = 0 == b ==>
;       (forall (k: Prims.pure_post (Prims.list a & Prims.list a)).
;           (forall (x: Prims.list a & Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;           (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;           (~(Nil? l) ==>
;             (forall (b: a) (b: Prims.list a).
;                 l == b :: b ==>
;                 n - 1 >= 0 /\
;                 (forall (return_val: Prims.nat).
;                     return_val == n - 1 ==> n - 1 << n \/ n - 1 === n /\ b << l)))))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___323
         (FStar.Pervasives.Native.tuple2
          uu___323
          uu___323
          (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1)
          (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(465,2-469,61)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(465,2-469,61)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(465,2-469,61)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(465,2-469,61)
       (not
        ;; def=FStar.List.Tot.Base.fst(465,5-465,10); use=FStar.List.Tot.Base.fst(465,5-465,10)
        (=
         (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
         (BoxBool true))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(465,2-469,61)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.bool)
          ;; def=FStar.List.Tot.Base.fst(465,5-469,61); use=FStar.List.Tot.Base.fst(465,5-469,61)
          (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)) @x1))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType
              @x2
              (Prims.pure_post
               uu___323
               (FStar.Pervasives.Native.tuple2
                uu___323
                uu___323
                (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1)
                (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1))))
             ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(465,2-469,61)
             (forall ((@x3 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(465,2-469,61)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(465,2-469,61)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(465,2-469,61)
            (and
             (implies
              ;; def=FStar.List.Tot.Base.fst(464,35-464,36); use=FStar.List.Tot.Base.fst(467,10-467,11)
              (and
               ;; def=FStar.List.Tot.Base.fst(464,35-464,36); use=FStar.List.Tot.Base.fst(467,10-467,11)
               (not
                ;; def=FStar.List.Tot.Base.fst(464,35-464,36); use=FStar.List.Tot.Base.fst(467,10-467,11)
                (BoxBool_proj_0
                 (Prims.uu___is_Nil
                  uu___323
                  x_db5744261ab0695bf5fbb95e51242ab2_1
                  x_2ea0f6243b207b81458a9a6decd6fcf8_3)))
               ;; def=FStar.List.Tot.Base.fst(464,35-464,36); use=FStar.List.Tot.Base.fst(467,10-467,11)
               (not
                ;; def=FStar.List.Tot.Base.fst(464,35-464,36); use=FStar.List.Tot.Base.fst(467,10-467,11)
                (BoxBool_proj_0
                 (Prims.uu___is_Cons
                  uu___323
                  x_db5744261ab0695bf5fbb95e51242ab2_1
                  x_2ea0f6243b207b81458a9a6decd6fcf8_3))))
              label_1)
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(465,2-469,61)
              (not
               ;; def=FStar.List.Tot.Base.fst(464,35-464,36); use=FStar.List.Tot.Base.fst(467,10-467,11)
               (BoxBool_proj_0
                (Prims.uu___is_Nil
                 uu___323
                 x_db5744261ab0695bf5fbb95e51242ab2_1
                 x_2ea0f6243b207b81458a9a6decd6fcf8_3)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(465,2-469,61)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_db5744261ab0695bf5fbb95e51242ab2_1)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(465,2-469,61)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1))
                     ;; def=FStar.List.Tot.Base.fst(464,35-469,13); use=FStar.List.Tot.Base.fst(467,10-469,13)
                     (=
                      x_2ea0f6243b207b81458a9a6decd6fcf8_3
                      (Prims.Cons uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1 @x3 @x4)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(465,2-469,61)
                    (and
                     ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(469,38-469,43)
                     (or
                      label_2
                      ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(469,38-469,43)
                      (>=
                       (BoxInt_proj_0
                        (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                       (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(465,2-469,61)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.nat)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(465,2-469,61)
                         (=
                          @x5
                          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                        ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(469,44-469,46)
                        (or
                         label_3
                         ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(469,44-469,46)
                         (Valid
                          ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(469,44-469,46)
                          (Prims.precedes
                           U_zero
                           U_zero
                           Prims.nat
                           Prims.nat
                           (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                           x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                         ;; def=FStar.List.Tot.Base.fst(464,27-469,61); use=FStar.List.Tot.Base.fst(469,44-469,46)
                         (and
                          ;; def=FStar.List.Tot.Base.fst(464,27-464,28); use=FStar.List.Tot.Base.fst(469,44-469,46)
                          (Valid
                           ;; def=FStar.List.Tot.Base.fst(464,27-464,28); use=FStar.List.Tot.Base.fst(469,44-469,46)
                           (Prims.op_Equals_Equals_Equals
                            U_zero
                            Prims.nat
                            Prims.nat
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                            x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                          ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(469,44-469,46)
                          (Valid
                           ;; def=FStar.List.Tot.Base.fst(465,2-469,61); use=FStar.List.Tot.Base.fst(469,44-469,46)
                           (Prims.precedes
                            uu___323
                            uu___323
                            (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1)
                            (Prims.list uu___323 x_db5744261ab0695bf5fbb95e51242ab2_1)
                            @x4
                            x_2ea0f6243b207b81458a9a6decd6fcf8_3)))))
                       :qid @query.7))))
                   :qid @query.6)))
                :qid @query.5)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.splitAt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.splitAt (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.splitAt.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___551 () Universe)
; a : Type (Type)
(declare-fun x_e0ae240acb709c8db8ce18bce141b24d_1 () Term)
; binder_x_e0ae240acb709c8db8ce18bce141b24d_1
;;; Fact-ids: 
(assert
 (! (HasType x_e0ae240acb709c8db8ce18bce141b24d_1 (Tm_type uu___551))
  :named binder_x_e0ae240acb709c8db8ce18bce141b24d_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_9f7c775923242890092369786e4aa29a_3 () Term)
; binder_x_9f7c775923242890092369786e4aa29a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_9f7c775923242890092369786e4aa29a_3
   (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1))
  :named binder_x_9f7c775923242890092369786e4aa29a_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Tot.Base.lemma_splitAt_snd_length (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Tot.Base.lemma_splitAt_snd_length@tok (Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   n <= FStar.List.Tot.Base.length l /\
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.splitAt n l)) =
;       FStar.List.Tot.Base.length l - n ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~((n, l)._1 = 0) /\ ~(Nil? (n, l)._2) /\ ~(Cons? (n, l)._2) ==> Prims.l_False) /\
;       (forall (b: Prims.list a).
;           (n, l) == (0, b) ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~((n, l)._1 = 0) ==>
;         (forall (b: Prims.int).
;             (n, l) == (b, []) ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? (n, l)._2) ==>
;           (forall (b: Prims.int) (b: a) (b: Prims.list a).
;               (n, l) == (b, b :: b) ==>
;               n - 1 >= 0 /\
;               (forall (return_val: Prims.nat).
;                   return_val == n - 1 ==>
;                   (n - 1 << n \/ n - 1 === n /\ b << l) /\
;                   (forall (any_result: Prims.list a).
;                       b == any_result ==>
;                       n - 1 <= FStar.List.Tot.Base.length b /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.splitAt
;                                     (n - 1)
;                                     b)) =
;                           FStar.List.Tot.Base.length b - (n - 1) ==>
;                           k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_splitAt_snd_length’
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
   ;; def=FStar.List.Tot.Base.fst(475,2-478,53); use=FStar.List.Tot.Base.fst(475,2-478,53)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(475,2-478,53)
       (<=
        (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2)
        (BoxInt_proj_0
         (FStar.List.Tot.Base.length
          uu___551
          x_e0ae240acb709c8db8ce18bce141b24d_1
          x_9f7c775923242890092369786e4aa29a_3)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(475,2-478,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Tot.Base.fst(474,13-474,56); use=FStar.List.Tot.Base.fst(475,2-478,53)
           (or
            label_2
            ;; def=FStar.List.Tot.Base.fst(474,13-474,56); use=FStar.List.Tot.Base.fst(475,2-478,53)
            (=
             (FStar.List.Tot.Base.length
              uu___551
              x_e0ae240acb709c8db8ce18bce141b24d_1
              (FStar.Pervasives.Native.snd
               uu___551
               uu___551
               (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
               (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
               (FStar.List.Tot.Base.splitAt
                uu___551
                x_e0ae240acb709c8db8ce18bce141b24d_1
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_9f7c775923242890092369786e4aa29a_3)))
             (Prims.op_Subtraction
              (FStar.List.Tot.Base.length
               uu___551
               x_e0ae240acb709c8db8ce18bce141b24d_1
               x_9f7c775923242890092369786e4aa29a_3)
              x_bb4e1c9af0265270f8e7a5f250f730e2_2))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(475,2-478,53)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(475,2-478,53)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(475,2-478,53)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(475,2-478,53)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(475,2-478,53)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(475,2-478,53)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(475,2-478,53)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(475,2-478,53)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(475,2-478,53)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(475,2-478,53)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(475,2-478,53)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(476,4-478,14); use=FStar.List.Tot.Base.fst(476,4-478,14)
           (and
            ;; def=FStar.List.Tot.Base.fst(476,4-476,8); use=FStar.List.Tot.Base.fst(476,4-476,8)
            (not
             ;; def=FStar.List.Tot.Base.fst(476,4-476,8); use=FStar.List.Tot.Base.fst(476,4-476,8)
             (=
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               uu___551
               Prims.int
               (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                uu___551
                Prims.int
                (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_9f7c775923242890092369786e4aa29a_3))
              (BoxInt 0)))
            ;; def=FStar.List.Tot.Base.fst(477,4-477,9); use=FStar.List.Tot.Base.fst(477,4-477,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(477,4-477,9); use=FStar.List.Tot.Base.fst(477,4-477,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___551
               x_e0ae240acb709c8db8ce18bce141b24d_1
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                uu___551
                Prims.int
                (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 uu___551
                 Prims.int
                 (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_9f7c775923242890092369786e4aa29a_3)))))
            ;; def=FStar.List.Tot.Base.fst(478,4-478,14); use=FStar.List.Tot.Base.fst(478,4-478,14)
            (not
             ;; def=FStar.List.Tot.Base.fst(478,4-478,14); use=FStar.List.Tot.Base.fst(478,4-478,14)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___551
               x_e0ae240acb709c8db8ce18bce141b24d_1
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                uu___551
                Prims.int
                (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 uu___551
                 Prims.int
                 (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                 x_bb4e1c9af0265270f8e7a5f250f730e2_2
                 x_9f7c775923242890092369786e4aa29a_3))))))
           label_3)
          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(475,2-478,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1))
              ;; def=FStar.List.Tot.Base.fst(475,8-476,8); use=FStar.List.Tot.Base.fst(475,8-476,8)
              (=
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                uu___551
                Prims.int
                (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_9f7c775923242890092369786e4aa29a_3)
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                uu___551
                Prims.int
                (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                (BoxInt 0)
                @x2)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
                 (ApplyTT @x1 @x3)))
               :qid @query.5)))
            :qid @query.4))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(475,2-478,53)
           (not
            ;; def=FStar.List.Tot.Base.fst(476,4-476,8); use=FStar.List.Tot.Base.fst(476,4-476,8)
            (=
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              uu___551
              Prims.int
              (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               uu___551
               Prims.int
               (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
               x_bb4e1c9af0265270f8e7a5f250f730e2_2
               x_9f7c775923242890092369786e4aa29a_3))
             (BoxInt 0)))
           ;; def=Prims.fst(355,2-355,39); use=FStar.List.Tot.Base.fst(475,2-478,53)
           (and
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(475,2-478,53)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.int)
                ;; def=FStar.List.Tot.Base.fst(475,8-477,9); use=FStar.List.Tot.Base.fst(475,8-477,9)
                (=
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  uu___551
                  Prims.int
                  (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                  x_9f7c775923242890092369786e4aa29a_3)
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  uu___551
                  Prims.int
                  (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                  @x2
                  (Prims.Nil uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 Prims.unit)
                  ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
                   (ApplyTT @x1 @x3)))
                 :qid @query.7)))
              :qid @query.6))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(475,2-478,53)
             (not
              ;; def=FStar.List.Tot.Base.fst(477,4-477,9); use=FStar.List.Tot.Base.fst(477,4-477,9)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___551
                x_e0ae240acb709c8db8ce18bce141b24d_1
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 uu___551
                 Prims.int
                 (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  uu___551
                  Prims.int
                  (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                  x_9f7c775923242890092369786e4aa29a_3)))))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(475,2-478,53)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 Prims.int)
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(475,2-478,53)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_e0ae240acb709c8db8ce18bce141b24d_1)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(475,2-478,53)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1))
                       ;; def=FStar.List.Tot.Base.fst(475,8-478,14); use=FStar.List.Tot.Base.fst(475,8-478,14)
                       (=
                        (FStar.Pervasives.Native.Mktuple2
                         U_zero
                         uu___551
                         Prims.int
                         (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                         x_bb4e1c9af0265270f8e7a5f250f730e2_2
                         x_9f7c775923242890092369786e4aa29a_3)
                        (FStar.Pervasives.Native.Mktuple2
                         U_zero
                         uu___551
                         Prims.int
                         (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                         @x2
                         (Prims.Cons uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1 @x3 @x4))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(475,2-478,53)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(478,43-478,50)
                       (or
                        label_4
                        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(478,43-478,50)
                        (>=
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(475,2-478,53)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.nat)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(475,2-478,53)
                           (=
                            @x5
                            (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(475,2-478,53)
                          (and
                           ;; def=FStar.List.Tot.Base.fst(471,44-478,53); use=FStar.List.Tot.Base.fst(478,51-478,53)
                           (or
                            label_5
                            ;; def=FStar.List.Tot.Base.fst(475,2-478,53); use=FStar.List.Tot.Base.fst(478,51-478,53)
                            (Valid
                             ;; def=FStar.List.Tot.Base.fst(475,2-478,53); use=FStar.List.Tot.Base.fst(478,51-478,53)
                             (Prims.precedes
                              U_zero
                              U_zero
                              Prims.nat
                              Prims.nat
                              (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                              x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                            ;; def=FStar.List.Tot.Base.fst(471,44-478,53); use=FStar.List.Tot.Base.fst(478,51-478,53)
                            (and
                             ;; def=FStar.List.Tot.Base.fst(471,44-471,45); use=FStar.List.Tot.Base.fst(478,51-478,53)
                             (Valid
                              ;; def=FStar.List.Tot.Base.fst(471,44-471,45); use=FStar.List.Tot.Base.fst(478,51-478,53)
                              (Prims.op_Equals_Equals_Equals
                               U_zero
                               Prims.nat
                               Prims.nat
                               (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                               x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                             ;; def=FStar.List.Tot.Base.fst(475,2-478,53); use=FStar.List.Tot.Base.fst(478,51-478,53)
                             (Valid
                              ;; def=FStar.List.Tot.Base.fst(475,2-478,53); use=FStar.List.Tot.Base.fst(478,51-478,53)
                              (Prims.precedes
                               uu___551
                               uu___551
                               (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                               (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                               @x4
                               x_9f7c775923242890092369786e4aa29a_3))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(475,2-478,53)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType
                                @x6
                                (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1))
                               ;; def=FStar.List.Tot.Base.fst(471,52-478,14); use=FStar.List.Tot.Base.fst(475,2-478,53)
                               (= @x4 @x6))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(478,18-478,42)
                              (and
                               ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(478,18-478,42)
                               (or
                                label_6
                                ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(478,18-478,42)
                                (<=
                                 (BoxInt_proj_0
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                   (BoxInt 1)))
                                 (BoxInt_proj_0
                                  (FStar.List.Tot.Base.length
                                   uu___551
                                   x_e0ae240acb709c8db8ce18bce141b24d_1
                                   @x4))))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(478,18-478,42)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType @x7 Prims.unit)
                                   ;; def=FStar.List.Tot.Base.fst(474,13-474,56); use=FStar.List.Tot.Base.fst(478,18-478,42)
                                   (=
                                    (FStar.List.Tot.Base.length
                                     uu___551
                                     x_e0ae240acb709c8db8ce18bce141b24d_1
                                     (FStar.Pervasives.Native.snd
                                      uu___551
                                      uu___551
                                      (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                                      (Prims.list uu___551 x_e0ae240acb709c8db8ce18bce141b24d_1)
                                      (FStar.List.Tot.Base.splitAt
                                       uu___551
                                       x_e0ae240acb709c8db8ce18bce141b24d_1
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                        (BoxInt 1))
                                       @x4)))
                                    (Prims.op_Subtraction
                                     (FStar.List.Tot.Base.length
                                      uu___551
                                      x_e0ae240acb709c8db8ce18bce141b24d_1
                                      @x4)
                                     (Prims.op_Subtraction
                                      x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                      (BoxInt 1)))))
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(478,18-478,42)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(478,18-478,42)
                                   (ApplyTT @x1 @x7)))
                                 :qid @query.13))))
                             :qid @query.12))))
                         :qid @query.11))))
                     :qid @query.10)))
                  :qid @query.9)))
               :qid @query.8)))))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.lemma_splitAt_snd_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___30 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ad19d4e5d45babbd9c988fd76538d83c (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named refinement_kinding_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; refinement_interpretation
;;; Fact-ids: 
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
; haseq for Tm_refine_ad19d4e5d45babbd9c988fd76538d83c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1))))
    :qid haseqTm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named haseqTm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; Encoding query formula : forall (a: Type) (l: Prims.list a {FStar.List.Tot.Base.length l > 0}).
;   (* - Could not prove post-condition *)
;   FStar.List.Tot.Base.length l - 1 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == FStar.List.Tot.Base.length l - 1 ==>
;       (forall (any_result: Prims.list a & Prims.list a).
;           FStar.List.Tot.Base.splitAt (FStar.List.Tot.Base.length l - 1) l == any_result ==>
;           (forall (b: Prims.list a) (b: Prims.list a).
;               any_result == (b, b) ==>
;               FStar.List.Tot.Base.length l - 1 >= 0 /\
;               (forall (return_val: Prims.nat).
;                   return_val == FStar.List.Tot.Base.length l - 1 ==>
;                   FStar.List.Tot.Base.length l - 1 <= FStar.List.Tot.Base.length l /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.splitAt
;                                 (FStar.List.Tot.Base.length l - 1)
;                                 l)) =
;                       FStar.List.Tot.Base.length l - (FStar.List.Tot.Base.length l - 1) ==>
;                       Cons? b)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unsnoc’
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
       (HasType @x0 (Tm_type uu___30))
       (HasType @x1 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c uu___30 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(483,17-486,11)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(484,23-484,37)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(484,23-484,37)
        (>=
         (BoxInt_proj_0
          (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___30 @x0 @x1) (BoxInt 1)))
         (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(483,17-486,11)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(483,17-486,11)
           (= @x2 (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___30 @x0 @x1) (BoxInt 1))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(483,17-486,11)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType
               @x3
               (FStar.Pervasives.Native.tuple2
                uu___30
                uu___30
                (Prims.list uu___30 @x0)
                (Prims.list uu___30 @x0)))
              ;; def=FStar.List.Tot.Base.fst(484,6-484,39); use=FStar.List.Tot.Base.fst(484,6-484,39)
              (=
               (FStar.List.Tot.Base.splitAt
                uu___30
                @x0
                (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___30 @x0 @x1) (BoxInt 1))
                @x1)
               @x3))
             ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(483,17-486,11)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Prims.list uu___30 @x0))
                ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(483,17-486,11)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (Prims.list uu___30 @x0))
                    ;; def=FStar.List.Tot.Base.fst(484,6-484,12); use=FStar.List.Tot.Base.fst(484,6-484,12)
                    (=
                     @x3
                     (FStar.Pervasives.Native.Mktuple2
                      uu___30
                      uu___30
                      (Prims.list uu___30 @x0)
                      (Prims.list uu___30 @x0)
                      @x4
                      @x5)))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(483,17-486,11)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(485,27-485,41)
                    (or
                     label_2
                     ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(485,27-485,41)
                     (>=
                      (BoxInt_proj_0
                       (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___30 @x0 @x1) (BoxInt 1)))
                      (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(483,17-486,11)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.nat)
                        ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(483,17-486,11)
                        (=
                         @x6
                         (Prims.op_Subtraction
                          (FStar.List.Tot.Base.length uu___30 @x0 @x1)
                          (BoxInt 1))))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(485,2-485,26)
                       (and
                        ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(485,2-485,26)
                        (or
                         label_3
                         ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(485,2-485,26)
                         (<=
                          (BoxInt_proj_0
                           (Prims.op_Subtraction
                            (FStar.List.Tot.Base.length uu___30 @x0 @x1)
                            (BoxInt 1)))
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___30 @x0 @x1))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(485,2-485,26)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.unit)
                            ;; def=FStar.List.Tot.Base.fst(474,13-474,56); use=FStar.List.Tot.Base.fst(485,2-485,26)
                            (=
                             (FStar.List.Tot.Base.length
                              uu___30
                              @x0
                              (FStar.Pervasives.Native.snd
                               uu___30
                               uu___30
                               (Prims.list uu___30 @x0)
                               (Prims.list uu___30 @x0)
                               (FStar.List.Tot.Base.splitAt
                                uu___30
                                @x0
                                (Prims.op_Subtraction
                                 (FStar.List.Tot.Base.length uu___30 @x0 @x1)
                                 (BoxInt 1))
                                @x1)))
                             (Prims.op_Subtraction
                              (FStar.List.Tot.Base.length uu___30 @x0 @x1)
                              (Prims.op_Subtraction
                               (FStar.List.Tot.Base.length uu___30 @x0 @x1)
                               (BoxInt 1)))))
                           ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Tot.Base.fst(486,9-486,11)
                           (or
                            label_4
                            ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Tot.Base.fst(486,9-486,11)
                            (BoxBool_proj_0 (Prims.uu___is_Cons uu___30 @x0 @x5))))
                          :qid @query.6))))
                      :qid @query.5))))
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

; QUERY ID: (FStar.List.Tot.Base.unsnoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f3a1334d3b10190c1395939660b6a4d8 (Universe Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___39 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (l: Prims.list a) (i: Prims.nat{i < FStar.List.Tot.Base.length l}).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list a & Prims.list a).
;     FStar.List.Tot.Base.splitAt i l == b ==>
;     (forall (b: Prims.list a) (b: Prims.list a).
;         b == (b, b) ==>
;         i <= FStar.List.Tot.Base.length l /\
;         (forall (pure_result: Prims.unit).
;             FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.splitAt i l
;                   )) =
;             FStar.List.Tot.Base.length l - i ==>
;             (forall (b: Prims.list a). b == b ==> ~(Cons? b) ==> Prims.l_False)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split3’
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
       (HasType @x0 (Tm_type uu___39))
       (HasType @x1 (Prims.list uu___39 @x0))
       (HasType @x2 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___39 @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(492,19-496,9)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (FStar.Pervasives.Native.tuple2
            uu___39
            uu___39
            (Prims.list uu___39 @x0)
            (Prims.list uu___39 @x0)))
          ;; def=FStar.List.Tot.Base.fst(493,6-493,27); use=FStar.List.Tot.Base.fst(493,6-493,27)
          (= (FStar.List.Tot.Base.splitAt uu___39 @x0 @x2 @x1) @x3))
         ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(492,19-496,9)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Prims.list uu___39 @x0))
            ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(492,19-496,9)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.list uu___39 @x0))
                ;; def=FStar.List.Tot.Base.fst(493,6-493,13); use=FStar.List.Tot.Base.fst(493,6-493,13)
                (=
                 @x3
                 (FStar.Pervasives.Native.Mktuple2
                  uu___39
                  uu___39
                  (Prims.list uu___39 @x0)
                  (Prims.list uu___39 @x0)
                  @x4
                  @x5)))
               ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(494,2-494,26)
               (and
                ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(494,2-494,26)
                (or
                 label_1
                 ;; def=FStar.List.Tot.Base.fst(473,14-473,29); use=FStar.List.Tot.Base.fst(494,2-494,26)
                 (<=
                  (BoxInt_proj_0 @x2)
                  (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___39 @x0 @x1))))
                ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(494,2-494,26)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.unit)
                    ;; def=FStar.List.Tot.Base.fst(474,13-474,56); use=FStar.List.Tot.Base.fst(494,2-494,26)
                    (=
                     (FStar.List.Tot.Base.length
                      uu___39
                      @x0
                      (FStar.Pervasives.Native.snd
                       uu___39
                       uu___39
                       (Prims.list uu___39 @x0)
                       (Prims.list uu___39 @x0)
                       (FStar.List.Tot.Base.splitAt uu___39 @x0 @x2 @x1)))
                     (Prims.op_Subtraction (FStar.List.Tot.Base.length uu___39 @x0 @x1) @x2)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(492,19-496,9)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (Prims.list uu___39 @x0))
                       ;; def=FStar.List.Tot.Base.fst(493,9-495,12); use=FStar.List.Tot.Base.fst(495,6-495,19)
                       (= @x5 @x7)
                       ;; def=FStar.List.Tot.Base.fst(495,6-495,12); use=FStar.List.Tot.Base.fst(495,6-495,12)
                       (not
                        ;; def=FStar.List.Tot.Base.fst(495,6-495,12); use=FStar.List.Tot.Base.fst(495,6-495,12)
                        (BoxBool_proj_0 (Prims.uu___is_Cons uu___39 @x0 @x7))))
                      label_2)
                     :qid @query.5)))
                  :qid @query.4))))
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

; QUERY ID: (FStar.List.Tot.Base.split3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.partition (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.partition.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.partition; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.partition.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.partition.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.partition.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.partition; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.partition.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.partition.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.partition.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.partition.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.partition.fuel_instrumented))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.partition
;;; Fact-ids: Name FStar.List.Tot.Base.partition; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.partition.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         @u1
         (Prims.list @u1 @x2)
         (Prims.list @u1 @x2)
         (Prims.Nil @u1 @x2)
         (Prims.Nil @u1 @x2))
        (ite
         (is-Prims.Cons @lb5)
         (let
           ((@lb6
             (FStar.List.Tot.Base.partition.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5))))
          (let ((@lb7 (ApplyTT @x3 (Prims.Cons_@hd @lb5))))
           (ite
            (= @lb7 (BoxBool true))
            (FStar.Pervasives.Native.Mktuple2
             @u1
             @u1
             (Prims.list @u1 @x2)
             (Prims.list @u1 @x2)
             (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb5) (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
             (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))
            (FStar.Pervasives.Native.Mktuple2
             @u1
             @u1
             (Prims.list @u1 @x2)
             (Prims.list @u1 @x2)
             (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)
             (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb5) (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.partition.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.partition.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.partition.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.partition; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.partition.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.tuple2 @u1 @u1 (Prims.list @u1 @x2) (Prims.list @u1 @x2))))
    :pattern ((FStar.List.Tot.Base.partition.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.partition.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.partition.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.partition; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(388,8-388,17); use=FStar.List.Tot.Base.fst(388,8-388,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1))))
    :pattern ((FStar.List.Tot.Base.partition @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.partition))
  :named typing_FStar.List.Tot.Base.partition))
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
(declare-fun uu___232 () Universe)
; 'a : Type (Type)
(declare-fun x_f26d146bf2e6f1d611ce97fdf11ea552_1 () Term)
; binder_x_f26d146bf2e6f1d611ce97fdf11ea552_1
;;; Fact-ids: 
(assert
 (! (HasType x_f26d146bf2e6f1d611ce97fdf11ea552_1 (Tm_type uu___232))
  :named binder_x_f26d146bf2e6f1d611ce97fdf11ea552_1))
; f : _: 'a -> Prims.bool (_: 'a -> Prims.bool)
(declare-fun x_deab942aad259b1bc56779808752b7ab_2 () Term)
; _: 'a -> bool
(declare-fun Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 (Universe) Term)
; kinding_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(502,35-507,26); use=FStar.List.Tot.Base.fst(507,8-507,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9))
  :named kinding_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(502,35-507,26); use=FStar.List.Tot.Base.fst(507,8-507,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9))
; interpretation_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(502,35-507,26); use=FStar.List.Tot.Base.fst(507,8-507,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(502,35-507,26); use=FStar.List.Tot.Base.fst(507,8-507,26)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_1254ec358d82ec72ced402c888ca7ed9))
; binder_x_deab942aad259b1bc56779808752b7ab_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_deab942aad259b1bc56779808752b7ab_2
   (Tm_arrow_1254ec358d82ec72ced402c888ca7ed9 uu___232))
  :named binder_x_deab942aad259b1bc56779808752b7ab_2))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_6ffb94f78a80637ba36694dddfc19115_3 () Term)
; binder_x_6ffb94f78a80637ba36694dddfc19115_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_6ffb94f78a80637ba36694dddfc19115_3
   (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1))
  :named binder_x_6ffb94f78a80637ba36694dddfc19115_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Tot.Base.partition_length (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Tot.Base.partition_length@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.length (FStar.Pervasives.Native.fst (FStar.List.Tot.Base.partition f l)) +
;       FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.partition f l)) =
;       FStar.List.Tot.Base.length l ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: 'a) (b: Prims.list 'a).
;             l == b :: b ==>
;             b << l /\
;             (forall (any_result: Prims.list 'a).
;                 b == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.List.Tot.Base.length (FStar.Pervasives.Native.fst (FStar.List.Tot.Base.partition
;                               f
;                               b)) +
;                     FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.partition
;                               f
;                               b)) =
;                     FStar.List.Tot.Base.length b ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec partition_length’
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
   ;; def=FStar.List.Tot.Base.fst(507,31-509,35); use=FStar.List.Tot.Base.fst(507,31-509,35)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(507,31-509,35)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Tot.Base.fst(505,37-506,80); use=FStar.List.Tot.Base.fst(507,31-509,35)
           (or
            label_2
            ;; def=FStar.List.Tot.Base.fst(505,37-506,80); use=FStar.List.Tot.Base.fst(507,31-509,35)
            (=
             (Prims.op_Addition
              (FStar.List.Tot.Base.length
               uu___232
               x_f26d146bf2e6f1d611ce97fdf11ea552_1
               (FStar.Pervasives.Native.fst
                uu___232
                uu___232
                (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                (FStar.List.Tot.Base.partition
                 uu___232
                 x_f26d146bf2e6f1d611ce97fdf11ea552_1
                 x_deab942aad259b1bc56779808752b7ab_2
                 x_6ffb94f78a80637ba36694dddfc19115_3)))
              (FStar.List.Tot.Base.length
               uu___232
               x_f26d146bf2e6f1d611ce97fdf11ea552_1
               (FStar.Pervasives.Native.snd
                uu___232
                uu___232
                (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                (FStar.List.Tot.Base.partition
                 uu___232
                 x_f26d146bf2e6f1d611ce97fdf11ea552_1
                 x_deab942aad259b1bc56779808752b7ab_2
                 x_6ffb94f78a80637ba36694dddfc19115_3))))
             (FStar.List.Tot.Base.length
              uu___232
              x_f26d146bf2e6f1d611ce97fdf11ea552_1
              x_6ffb94f78a80637ba36694dddfc19115_3))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(507,31-509,35)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(507,31-509,35)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(507,31-509,35)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(507,31-509,35)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(507,31-509,35)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(507,31-509,35)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(507,31-509,35)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(507,31-509,35)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(507,31-509,35)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(507,31-509,35)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(507,31-509,35)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(507,27-507,28); use=FStar.List.Tot.Base.fst(507,37-507,38)
           (and
            ;; def=FStar.List.Tot.Base.fst(507,27-507,28); use=FStar.List.Tot.Base.fst(507,37-507,38)
            (not
             ;; def=FStar.List.Tot.Base.fst(507,27-507,28); use=FStar.List.Tot.Base.fst(507,37-507,38)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___232
               x_f26d146bf2e6f1d611ce97fdf11ea552_1
               x_6ffb94f78a80637ba36694dddfc19115_3)))
            ;; def=FStar.List.Tot.Base.fst(507,27-507,28); use=FStar.List.Tot.Base.fst(507,37-507,38)
            (not
             ;; def=FStar.List.Tot.Base.fst(507,27-507,28); use=FStar.List.Tot.Base.fst(507,37-507,38)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___232
               x_f26d146bf2e6f1d611ce97fdf11ea552_1
               x_6ffb94f78a80637ba36694dddfc19115_3))))
           label_3)
          (implies
           ;; def=FStar.List.Tot.Base.fst(507,27-508,6); use=FStar.List.Tot.Base.fst(507,37-508,6)
           (=
            x_6ffb94f78a80637ba36694dddfc19115_3
            (Prims.Nil uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(507,31-509,35)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(507,31-509,35)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(507,31-509,35)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(507,31-509,35)
           (not
            ;; def=FStar.List.Tot.Base.fst(507,27-507,28); use=FStar.List.Tot.Base.fst(507,37-507,38)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___232
              x_f26d146bf2e6f1d611ce97fdf11ea552_1
              x_6ffb94f78a80637ba36694dddfc19115_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(507,31-509,35)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(507,31-509,35)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1))
                  ;; def=FStar.List.Tot.Base.fst(507,27-509,10); use=FStar.List.Tot.Base.fst(507,37-509,10)
                  (=
                   x_6ffb94f78a80637ba36694dddfc19115_3
                   (Prims.Cons uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(507,31-509,35)
                 (and
                  ;; def=FStar.List.Tot.Base.fst(507,31-509,35); use=FStar.List.Tot.Base.fst(509,33-509,35)
                  (or
                   label_4
                   ;; def=FStar.List.Tot.Base.fst(507,31-509,35); use=FStar.List.Tot.Base.fst(509,33-509,35)
                   (Valid
                    ;; def=FStar.List.Tot.Base.fst(507,31-509,35); use=FStar.List.Tot.Base.fst(509,33-509,35)
                    (Prims.precedes
                     uu___232
                     uu___232
                     (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                     (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                     @x3
                     x_6ffb94f78a80637ba36694dddfc19115_3)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(507,31-509,35)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1))
                      ;; def=FStar.List.Tot.Base.fst(503,23-509,10); use=FStar.List.Tot.Base.fst(507,31-509,35)
                      (= @x3 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(509,14-509,30)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.List.Tot.Base.fst(505,37-506,80); use=FStar.List.Tot.Base.fst(509,14-509,30)
                         (=
                          (Prims.op_Addition
                           (FStar.List.Tot.Base.length
                            uu___232
                            x_f26d146bf2e6f1d611ce97fdf11ea552_1
                            (FStar.Pervasives.Native.fst
                             uu___232
                             uu___232
                             (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                             (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                             (FStar.List.Tot.Base.partition
                              uu___232
                              x_f26d146bf2e6f1d611ce97fdf11ea552_1
                              x_deab942aad259b1bc56779808752b7ab_2
                              @x3)))
                           (FStar.List.Tot.Base.length
                            uu___232
                            x_f26d146bf2e6f1d611ce97fdf11ea552_1
                            (FStar.Pervasives.Native.snd
                             uu___232
                             uu___232
                             (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                             (Prims.list uu___232 x_f26d146bf2e6f1d611ce97fdf11ea552_1)
                             (FStar.List.Tot.Base.partition
                              uu___232
                              x_f26d146bf2e6f1d611ce97fdf11ea552_1
                              x_deab942aad259b1bc56779808752b7ab_2
                              @x3))))
                          (FStar.List.Tot.Base.length
                           uu___232
                           x_f26d146bf2e6f1d611ce97fdf11ea552_1
                           @x3)))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(509,14-509,30)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(509,14-509,30)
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

; QUERY ID: (FStar.List.Tot.Base.partition_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.bool_of_compare (Universe Term Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.compare_of_bool (Term Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.compare_of_bool@tok () Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
; rel: (_: a -> _: a -> bool) -> x: a -> y: a -> int
(declare-fun Tm_arrow_8b54d4820d055c327440d0d4811d3a33 () Term)
; _: a -> _: a -> int
(declare-fun Tm_arrow_8f815847576b06a4541db89ea75d8ba6 (Term Universe) Term)
; _: a -> _: a -> bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,76); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_8b54d4820d055c327440d0d4811d3a33)
     (and
      ;; def=FStar.List.Tot.Base.fst(529,23-529,76); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
          (HasType @x3 @x1)
          (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Prims.int))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(529,23-529,76); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33.2))
      ;; def=FStar.List.Tot.Base.fst(529,23-529,76); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33.3))
      ;; def=FStar.List.Tot.Base.fst(529,23-529,76); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
          (HasType @x3 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_8b54d4820d055c327440d0d4811d3a33))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_8b54d4820d055c327440d0d4811d3a33))
; interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(519,23-519,51); use=FStar.List.Tot.Base.fst(519,34-520,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(519,23-519,51); use=FStar.List.Tot.Base.fst(519,34-520,19)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(519,23-519,51); use=FStar.List.Tot.Base.fst(519,34-520,19)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
; interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
; Equation for FStar.List.Tot.Base.bool_of_compare
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(520,4-520,19); use=FStar.List.Tot.Base.fst(520,4-520,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4)
     (Prims.op_LessThan (ApplyTT (ApplyTT @x2 @x3) @x4) (BoxInt 0)))
    :pattern ((FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.List.Tot.Base.bool_of_compare))
  :named equation_FStar.List.Tot.Base.bool_of_compare))
; Equation for FStar.List.Tot.Base.compare_of_bool
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(530,4-530,19); use=FStar.List.Tot.Base.fst(530,4-530,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.compare_of_bool @x0 @x1 @x2 @x3)
     (let ((@lb4 (ApplyTT (ApplyTT @x1 @x2) @x3)))
      (ite
       (= @lb4 (BoxBool true))
       (BoxInt -1)
       (let ((@lb5 (Prims.op_Equality @x0 @x2 @x3)))
        (ite (= @lb5 (BoxBool true)) (BoxInt 0) (BoxInt 1))))))
    :pattern ((FStar.List.Tot.Base.compare_of_bool @x0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.compare_of_bool))
  :named equation_FStar.List.Tot.Base.compare_of_bool))
; function token typing
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(530,4-530,19); use=FStar.List.Tot.Base.fst(530,4-530,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.List.Tot.Base.compare_of_bool@tok Tm_arrow_8b54d4820d055c327440d0d4811d3a33))
     ;; def=FStar.List.Tot.Base.fst(530,4-530,19); use=FStar.List.Tot.Base.fst(530,4-530,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.compare_of_bool@tok @x1) @x2) @x3)
         @x4)
        (FStar.List.Tot.Base.compare_of_bool @x1 @x2 @x3 @x4))
       :pattern ((FStar.List.Tot.Base.compare_of_bool @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.List.Tot.Base.compare_of_bool.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.compare_of_bool@tok))
    :qid function_token_typing_FStar.List.Tot.Base.compare_of_bool))
  :named function_token_typing_FStar.List.Tot.Base.compare_of_bool))
; kinding_Tm_arrow_8b54d4820d055c327440d0d4811d3a33
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! (HasType Tm_arrow_8b54d4820d055c327440d0d4811d3a33 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_8b54d4820d055c327440d0d4811d3a33))
; kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(519,23-519,51); use=FStar.List.Tot.Base.fst(519,34-520,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
  :named kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
; kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; Name-token correspondence
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(530,4-530,19); use=FStar.List.Tot.Base.fst(530,4-530,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.compare_of_bool@tok @x0) @x1) @x2) @x3)
     (FStar.List.Tot.Base.compare_of_bool @x0 @x1 @x2 @x3))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.compare_of_bool@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.List.Tot.Base.compare_of_bool))
  :named token_correspondence_FStar.List.Tot.Base.compare_of_bool))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(520,4-520,19); use=FStar.List.Tot.Base.fst(520,4-520,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.List.Tot.Base.bool_of_compare))
  :named typing_FStar.List.Tot.Base.bool_of_compare))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(530,4-530,19); use=FStar.List.Tot.Base.fst(530,4-530,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))
      (HasType @x2 @x0)
      (HasType @x3 @x0))
     (HasType (FStar.List.Tot.Base.compare_of_bool @x0 @x1 @x2 @x3) Prims.int))
    :pattern ((FStar.List.Tot.Base.compare_of_bool @x0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.compare_of_bool))
  :named typing_FStar.List.Tot.Base.compare_of_bool))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.List.Tot.Base.compare_of_bool@tok))
  :named @kick_partial_app_168a5a7933bf2aec40b9569f3322d078))
; Encoding query formula : forall (a: Prims.eqtype) (f: (_: a -> _: a -> Prims.bool)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: a).
;             FStar.List.Tot.Base.bool_of_compare (FStar.List.Tot.Base.compare_of_bool f) x y == f x y
;         ) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let compare_of_bool_of_compare’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(537,4-537,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.List.Tot.Base.fst(536,10-536,72); use=FStar.List.Tot.Base.fst(537,4-537,6)
              (forall ((@x4 Term) (@x5 Term))
               (! (implies
                 (and (HasType @x4 @x0) (HasType @x5 @x0))
                 ;; def=FStar.List.Tot.Base.fst(536,23-536,71); use=FStar.List.Tot.Base.fst(537,4-537,6)
                 (or
                  label_2
                  ;; def=FStar.List.Tot.Base.fst(536,23-536,71); use=FStar.List.Tot.Base.fst(537,4-537,6)
                  (=
                   (FStar.List.Tot.Base.bool_of_compare
                    U_zero
                    @x0
                    (ApplyTT (ApplyTT FStar.List.Tot.Base.compare_of_bool@tok @x0) @x1)
                    @x4
                    @x5)
                   (ApplyTT (ApplyTT @x1 @x4) @x5))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(537,4-537,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(537,4-537,6)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(537,4-537,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(537,4-537,6)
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

; QUERY ID: (FStar.List.Tot.Base.compare_of_bool_of_compare, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.bool_of_compare@tok (Universe) Term)
; f: (_: a -> _: a -> int) -> x: a -> y: a -> bool
(declare-fun Tm_arrow_0578894bbf2b69567981afec6734a87a (Universe) Term)
; interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(519,23-519,74); use=FStar.List.Tot.Base.fst(519,34-520,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0578894bbf2b69567981afec6734a87a @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(519,23-519,74); use=FStar.List.Tot.Base.fst(519,34-520,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(519,23-519,74); use=FStar.List.Tot.Base.fst(519,34-520,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a.2))
      ;; def=FStar.List.Tot.Base.fst(519,23-519,74); use=FStar.List.Tot.Base.fst(519,34-520,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a.3))
      ;; def=FStar.List.Tot.Base.fst(519,23-519,74); use=FStar.List.Tot.Base.fst(519,34-520,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0578894bbf2b69567981afec6734a87a @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_0578894bbf2b69567981afec6734a87a))
; function token typing
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(520,4-520,19); use=FStar.List.Tot.Base.fst(520,4-520,19)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.bool_of_compare@tok @u0)
     (Tm_arrow_0578894bbf2b69567981afec6734a87a @u0))
    :pattern ((FStar.List.Tot.Base.bool_of_compare@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.bool_of_compare))
  :named function_token_typing_FStar.List.Tot.Base.bool_of_compare))
; kinding_Tm_arrow_0578894bbf2b69567981afec6734a87a
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(519,23-519,74); use=FStar.List.Tot.Base.fst(519,34-520,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0578894bbf2b69567981afec6734a87a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_0578894bbf2b69567981afec6734a87a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_0578894bbf2b69567981afec6734a87a))
  :named kinding_Tm_arrow_0578894bbf2b69567981afec6734a87a))
; Name-token correspondence
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(520,4-520,19); use=FStar.List.Tot.Base.fst(520,4-520,19)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(520,4-520,19); use=FStar.List.Tot.Base.fst(520,4-520,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.bool_of_compare@tok @u0) @x1) @x2) @x3)
        @x4)
       (FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.bool_of_compare@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.List.Tot.Base.bool_of_compare.1))
    :pattern ((FStar.List.Tot.Base.bool_of_compare@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.bool_of_compare))
  :named token_correspondence_FStar.List.Tot.Base.bool_of_compare))
(push) ;; push{1
; universe local constant
(declare-fun uu___307 () Universe)
; 'a : Type (Type)
(declare-fun x_34899a57732ba4287da1d64e61ff2e98_1 () Term)
; binder_x_34899a57732ba4287da1d64e61ff2e98_1
;;; Fact-ids: 
(assert
 (! (HasType x_34899a57732ba4287da1d64e61ff2e98_1 (Tm_type uu___307))
  :named binder_x_34899a57732ba4287da1d64e61ff2e98_1))
; f : _: 'a -> _: 'a -> Prims.int (_: 'a -> _: 'a -> Prims.int)
(declare-fun x_f788ff6be1bd4659b01778e151006ed0_2 () Term)
; _: 'a -> _: 'a -> int
(declare-fun Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 (Universe) Term)
; kinding_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,31-544,18); use=FStar.List.Tot.Base.fst(544,8-544,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5))
  :named kinding_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,31-544,18); use=FStar.List.Tot.Base.fst(544,8-544,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5))
; interpretation_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,31-544,18); use=FStar.List.Tot.Base.fst(544,8-544,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(543,31-544,18); use=FStar.List.Tot.Base.fst(544,8-544,18)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_34899a57732ba4287da1d64e61ff2e98_1)
          (HasType @x3 x_34899a57732ba4287da1d64e61ff2e98_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(543,31-544,18); use=FStar.List.Tot.Base.fst(544,8-544,18)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_34899a57732ba4287da1d64e61ff2e98_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5))
; binder_x_f788ff6be1bd4659b01778e151006ed0_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_f788ff6be1bd4659b01778e151006ed0_2
   (Tm_arrow_afbbaba69f97dc6935eed0c8a61422c5 uu___307))
  :named binder_x_f788ff6be1bd4659b01778e151006ed0_2))
; uu___1 : Prims.list 'a (Prims.list 'a)
(declare-fun x_46510d305f8654f76f15050679fa2998_3 () Term)
; binder_x_46510d305f8654f76f15050679fa2998_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_46510d305f8654f76f15050679fa2998_3
   (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1))
  :named binder_x_46510d305f8654f76f15050679fa2998_3))

(declare-fun Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,39-549,50); use=FStar.List.Tot.Base.fst(543,39-549,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cfeee64f63b26abe40129b3d3a8bc971))
  :named refinement_kinding_Tm_refine_cfeee64f63b26abe40129b3d3a8bc971))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,39-549,50); use=FStar.List.Tot.Base.fst(543,39-549,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
      ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.List.Tot.Base.length @u2 @x3 @x1)
        (FStar.List.Tot.Base.length
         @u2
         x_34899a57732ba4287da1d64e61ff2e98_1
         x_46510d305f8654f76f15050679fa2998_3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_cfeee64f63b26abe40129b3d3a8bc971))
  :named refinement_interpretation_Tm_refine_cfeee64f63b26abe40129b3d3a8bc971))
; haseq for Tm_refine_cfeee64f63b26abe40129b3d3a8bc971
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,39-549,50); use=FStar.List.Tot.Base.fst(543,39-549,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u0 @x1))))
    :qid haseqTm_refine_cfeee64f63b26abe40129b3d3a8bc971))
  :named haseqTm_refine_cfeee64f63b26abe40129b3d3a8bc971))
(declare-fun FStar.List.Tot.Base.sortWith (Universe Term Term Term) Term)


; _: (_: 'a -> _: 'a -> int) -> l: list 'a {length l << length _} -> Tot (list 'a)
(declare-fun Tm_arrow_595d1f532c8f5d2f54844f4d615832af (Universe) Term)
; kinding_Tm_arrow_595d1f532c8f5d2f54844f4d615832af
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,31-549,50); use=FStar.List.Tot.Base.fst(543,15-549,50)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_595d1f532c8f5d2f54844f4d615832af))
  :named kinding_Tm_arrow_595d1f532c8f5d2f54844f4d615832af))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,31-549,50); use=FStar.List.Tot.Base.fst(543,15-549,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_595d1f532c8f5d2f54844f4d615832af))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_595d1f532c8f5d2f54844f4d615832af))
; interpretation_Tm_arrow_595d1f532c8f5d2f54844f4d615832af
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(543,31-549,50); use=FStar.List.Tot.Base.fst(543,15-549,50)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(543,31-549,50); use=FStar.List.Tot.Base.fst(543,15-549,50)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_595d1f532c8f5d2f54844f4d615832af.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(543,31-549,50); use=FStar.List.Tot.Base.fst(543,15-549,50)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_595d1f532c8f5d2f54844f4d615832af.2))
      ;; def=FStar.List.Tot.Base.fst(543,31-549,50); use=FStar.List.Tot.Base.fst(543,15-549,50)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_595d1f532c8f5d2f54844f4d615832af.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_595d1f532c8f5d2f54844f4d615832af))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_595d1f532c8f5d2f54844f4d615832af))
(declare-fun FStar.List.Tot.Base.sortWith@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(544,8-544,16); use=FStar.List.Tot.Base.fst(544,8-544,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(544,8-544,16); use=FStar.List.Tot.Base.fst(544,8-544,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.sortWith@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.sortWith @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.sortWith@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.sortWith @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.sortWith.1))
    :pattern ((FStar.List.Tot.Base.sortWith@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.sortWith))
  :named token_correspondence_FStar.List.Tot.Base.sortWith))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(544,8-544,16); use=FStar.List.Tot.Base.fst(544,8-544,16)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.sortWith@tok @u0)
     (Tm_arrow_595d1f532c8f5d2f54844f4d615832af @u0))
    :pattern ((FStar.List.Tot.Base.sortWith@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.sortWith))
  :named function_token_typing_FStar.List.Tot.Base.sortWith))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(544,8-544,16); use=FStar.List.Tot.Base.fst(544,8-544,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u0))
      (HasType @x3 (Tm_refine_cfeee64f63b26abe40129b3d3a8bc971 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.sortWith @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.sortWith @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.sortWith))
  :named typing_FStar.List.Tot.Base.sortWith))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.bool_of_compare@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.List.Tot.Base.bool_of_compare @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_97be0913495d0179a043fcff8b1ac114))
  :named @kick_partial_app_97be0913495d0179a043fcff8b1ac114))


; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         _ == b :: b ==>
;         (forall (b: Prims.list 'a & Prims.list 'a).
;             FStar.List.Tot.Base.partition (FStar.List.Tot.Base.bool_of_compare f b) b == b ==>
;             (forall (b: Prims.list 'a) (b: Prims.list 'a).
;                 b == (b, b) ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.List.Tot.Base.length (FStar.Pervasives.Native.fst (FStar.List.Tot.Base.partition
;                               (FStar.List.Tot.Base.bool_of_compare f b)
;                               b)) +
;                     FStar.List.Tot.Base.length (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.partition
;                               (FStar.List.Tot.Base.bool_of_compare f b)
;                               b)) =
;                     FStar.List.Tot.Base.length b ==>
;                     FStar.List.Tot.Base.length b << FStar.List.Tot.Base.length _ /\
;                     (forall (any_result: Prims.list 'a).
;                         b == any_result ==>
;                         (forall (any_result: Prims.list 'a).
;                             FStar.List.Tot.Base.sortWith f b == any_result ==>
;                             FStar.List.Tot.Base.length b << FStar.List.Tot.Base.length _)))))))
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post uu___307 (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(544,21-549,50)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(544,21-549,50)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(544,21-549,50)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(544,21-549,50)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
        (and
         ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
         (not
          ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___307
            x_34899a57732ba4287da1d64e61ff2e98_1
            x_46510d305f8654f76f15050679fa2998_3)))
         ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
         (not
          ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___307
            x_34899a57732ba4287da1d64e61ff2e98_1
            x_46510d305f8654f76f15050679fa2998_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(544,21-549,50)
        (not
         ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___307
           x_34899a57732ba4287da1d64e61ff2e98_1
           x_46510d305f8654f76f15050679fa2998_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(544,21-549,50)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_34899a57732ba4287da1d64e61ff2e98_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(544,21-549,50)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1))
               ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
               (=
                x_46510d305f8654f76f15050679fa2998_3
                (Prims.Cons uu___307 x_34899a57732ba4287da1d64e61ff2e98_1 @x1 @x2)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(544,21-549,50)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (FStar.Pervasives.Native.tuple2
                    uu___307
                    uu___307
                    (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                    (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)))
                  ;; def=FStar.List.Tot.Base.fst(547,9-547,56); use=FStar.List.Tot.Base.fst(547,9-547,56)
                  (=
                   (FStar.List.Tot.Base.partition
                    uu___307
                    x_34899a57732ba4287da1d64e61ff2e98_1
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.List.Tot.Base.bool_of_compare@tok uu___307)
                       x_34899a57732ba4287da1d64e61ff2e98_1)
                      x_f788ff6be1bd4659b01778e151006ed0_2)
                     @x1)
                    @x2)
                   @x3))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(544,21-549,50)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(544,21-549,50)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1))
                        ;; def=FStar.List.Tot.Base.fst(547,9-547,15); use=FStar.List.Tot.Base.fst(547,9-547,15)
                        (=
                         @x3
                         (FStar.Pervasives.Native.Mktuple2
                          uu___307
                          uu___307
                          (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                          (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                          @x4
                          @x5)))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(548,5-548,21)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Prims.unit)
                           ;; def=FStar.List.Tot.Base.fst(505,37-506,80); use=FStar.List.Tot.Base.fst(548,5-548,21)
                           (=
                            (Prims.op_Addition
                             (FStar.List.Tot.Base.length
                              uu___307
                              x_34899a57732ba4287da1d64e61ff2e98_1
                              (FStar.Pervasives.Native.fst
                               uu___307
                               uu___307
                               (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                               (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                               (FStar.List.Tot.Base.partition
                                uu___307
                                x_34899a57732ba4287da1d64e61ff2e98_1
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.List.Tot.Base.bool_of_compare@tok uu___307)
                                   x_34899a57732ba4287da1d64e61ff2e98_1)
                                  x_f788ff6be1bd4659b01778e151006ed0_2)
                                 @x1)
                                @x2)))
                             (FStar.List.Tot.Base.length
                              uu___307
                              x_34899a57732ba4287da1d64e61ff2e98_1
                              (FStar.Pervasives.Native.snd
                               uu___307
                               uu___307
                               (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                               (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1)
                               (FStar.List.Tot.Base.partition
                                uu___307
                                x_34899a57732ba4287da1d64e61ff2e98_1
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.List.Tot.Base.bool_of_compare@tok uu___307)
                                   x_34899a57732ba4287da1d64e61ff2e98_1)
                                  x_f788ff6be1bd4659b01778e151006ed0_2)
                                 @x1)
                                @x2))))
                            (FStar.List.Tot.Base.length
                             uu___307
                             x_34899a57732ba4287da1d64e61ff2e98_1
                             @x2)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(544,21-549,50)
                          (and
                           ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(549,24-549,26)
                           (or
                            label_2
                            ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(549,24-549,26)
                            (Valid
                             ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(549,24-549,26)
                             (Prims.precedes
                              U_zero
                              U_zero
                              Prims.nat
                              Prims.nat
                              (FStar.List.Tot.Base.length
                               uu___307
                               x_34899a57732ba4287da1d64e61ff2e98_1
                               @x5)
                              (FStar.List.Tot.Base.length
                               uu___307
                               x_34899a57732ba4287da1d64e61ff2e98_1
                               x_46510d305f8654f76f15050679fa2998_3))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(544,21-549,50)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType
                                @x7
                                (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1))
                               ;; def=FStar.List.Tot.Base.fst(543,39-547,15); use=FStar.List.Tot.Base.fst(544,21-549,50)
                               (= @x5 @x7))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(544,21-549,50)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x8
                                   (Prims.list uu___307 x_34899a57732ba4287da1d64e61ff2e98_1))
                                  ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(544,21-549,50)
                                  (=
                                   (FStar.List.Tot.Base.sortWith
                                    uu___307
                                    x_34899a57732ba4287da1d64e61ff2e98_1
                                    x_f788ff6be1bd4659b01778e151006ed0_2
                                    @x5)
                                   @x8))
                                 ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(549,47-549,49)
                                 (or
                                  label_3
                                  ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(549,47-549,49)
                                  (Valid
                                   ;; def=FStar.List.Tot.Base.fst(544,21-549,50); use=FStar.List.Tot.Base.fst(549,47-549,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    Prims.nat
                                    Prims.nat
                                    (FStar.List.Tot.Base.length
                                     uu___307
                                     x_34899a57732ba4287da1d64e61ff2e98_1
                                     @x4)
                                    (FStar.List.Tot.Base.length
                                     uu___307
                                     x_34899a57732ba4287da1d64e61ff2e98_1
                                     x_46510d305f8654f76f15050679fa2998_3)))))
                                :qid @query.9)))
                             :qid @query.8))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.sortWith, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___215 () Universe)
; a : Type (Type)
(declare-fun x_dbdf9845a0804ea5c0d36b308a693cbf_1 () Term)
; binder_x_dbdf9845a0804ea5c0d36b308a693cbf_1
;;; Fact-ids: 
(assert
 (! (HasType x_dbdf9845a0804ea5c0d36b308a693cbf_1 (Tm_type uu___215))
  :named binder_x_dbdf9845a0804ea5c0d36b308a693cbf_1))
; l1 : Prims.list a (Prims.list a)
(declare-fun x_3ca35961feb9b7eab8aadf98ccbe5577_2 () Term)
; binder_x_3ca35961feb9b7eab8aadf98ccbe5577_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3ca35961feb9b7eab8aadf98ccbe5577_2
   (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
  :named binder_x_3ca35961feb9b7eab8aadf98ccbe5577_2))
; l2 : Prims.list a (Prims.list a)
(declare-fun x_3ca35961feb9b7eab8aadf98ccbe5577_3 () Term)
; binder_x_3ca35961feb9b7eab8aadf98ccbe5577_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3ca35961feb9b7eab8aadf98ccbe5577_3
   (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
  :named binder_x_3ca35961feb9b7eab8aadf98ccbe5577_3))
(declare-fun Tm_refine_035af78ab98311e112f263ce4e110ae2 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,40-559,48); use=FStar.List.Tot.Base.fst(552,40-559,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_035af78ab98311e112f263ce4e110ae2))
  :named refinement_kinding_Tm_refine_035af78ab98311e112f263ce4e110ae2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,40-559,48); use=FStar.List.Tot.Base.fst(552,40-559,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(557,2-559,48)
      ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(557,2-559,48)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(557,2-559,48)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
        @x1
        x_3ca35961feb9b7eab8aadf98ccbe5577_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_035af78ab98311e112f263ce4e110ae2))
  :named refinement_interpretation_Tm_refine_035af78ab98311e112f263ce4e110ae2))
; haseq for Tm_refine_035af78ab98311e112f263ce4e110ae2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,40-559,48); use=FStar.List.Tot.Base.fst(552,40-559,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u0 @x1))))
    :qid haseqTm_refine_035af78ab98311e112f263ce4e110ae2))
  :named haseqTm_refine_035af78ab98311e112f263ce4e110ae2))
(declare-fun FStar.List.Tot.Base.strict_suffix_of (Universe Term Term Term) Term)

(declare-fun Tm_refine_cba6401628c885794dc6dccf2cde6b71 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_cba6401628c885794dc6dccf2cde6b71 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_cba6401628c885794dc6dccf2cde6b71))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(553,7-553,11); use=FStar.List.Tot.Base.fst(553,7-553,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_cba6401628c885794dc6dccf2cde6b71)
     (HasTypeFuel @u0 @x1 Prims.prop))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_cba6401628c885794dc6dccf2cde6b71))
    :qid refinement_interpretation_Tm_refine_cba6401628c885794dc6dccf2cde6b71))
  :named refinement_interpretation_Tm_refine_cba6401628c885794dc6dccf2cde6b71))
; haseq for Tm_refine_cba6401628c885794dc6dccf2cde6b71
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_cba6401628c885794dc6dccf2cde6b71))
   (Valid (Prims.hasEq U_zero Prims.prop)))
  :named haseqTm_refine_cba6401628c885794dc6dccf2cde6b71))
; l1: list a -> l2: list a {l2 << l2} -> Pure prop
(declare-fun Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab (Universe) Term)
; kinding_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,30-559,48); use=FStar.List.Tot.Base.fst(552,30-559,48)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab))
  :named kinding_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,30-559,48); use=FStar.List.Tot.Base.fst(552,30-559,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab))
; interpretation_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,30-559,48); use=FStar.List.Tot.Base.fst(552,30-559,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(552,30-559,48); use=FStar.List.Tot.Base.fst(552,30-559,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          Tm_refine_cba6401628c885794dc6dccf2cde6b71))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(552,30-559,48); use=FStar.List.Tot.Base.fst(552,30-559,48)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab.2))
      ;; def=FStar.List.Tot.Base.fst(552,30-559,48); use=FStar.List.Tot.Base.fst(552,30-559,48)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab))
(declare-fun FStar.List.Tot.Base.strict_suffix_of@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,8-552,24); use=FStar.List.Tot.Base.fst(552,8-552,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(552,8-552,24); use=FStar.List.Tot.Base.fst(552,8-552,24)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.strict_suffix_of@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.strict_suffix_of @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.strict_suffix_of@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.strict_suffix_of @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.strict_suffix_of.1))
    :pattern ((FStar.List.Tot.Base.strict_suffix_of@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.strict_suffix_of))
  :named token_correspondence_FStar.List.Tot.Base.strict_suffix_of))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,8-552,24); use=FStar.List.Tot.Base.fst(552,8-552,24)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.strict_suffix_of@tok @u0)
     (Tm_arrow_90538e536dbe6ecaa617a8ff028a9bab @u0))
    :pattern ((FStar.List.Tot.Base.strict_suffix_of@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.strict_suffix_of))
  :named function_token_typing_FStar.List.Tot.Base.strict_suffix_of))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(552,8-552,24); use=FStar.List.Tot.Base.fst(552,8-552,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_035af78ab98311e112f263ce4e110ae2 @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.strict_suffix_of @u0 @x1 @x2 @x3)
      Tm_refine_cba6401628c885794dc6dccf2cde6b71))
    :pattern ((FStar.List.Tot.Base.strict_suffix_of @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.strict_suffix_of))
  :named typing_FStar.List.Tot.Base.strict_suffix_of))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.prop).
;   (forall (pure_result: Prims.prop). p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.prop).
;       (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;       (~(Nil? l2) /\ ~(Cons? l2) ==> Prims.l_False) /\
;       (~(Nil? l2) ==> (forall (b: a) (b: Prims.list a). l2 == b :: b ==> ~(l1 == b) ==> b << l2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec strict_suffix_of’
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
   ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(557,2-559,48)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.prop))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(557,2-559,48)
       (forall ((@x1 Term))
        (! (implies
          (or label_1 (HasType @x1 Prims.prop))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(557,2-559,48)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(557,2-559,48)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(557,2-559,48)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(557,2-559,48)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.prop))
          ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(557,2-559,48)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(557,2-559,48)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(557,2-559,48)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(557,2-559,48)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(552,40-552,42); use=FStar.List.Tot.Base.fst(557,8-557,10)
           (and
            ;; def=FStar.List.Tot.Base.fst(552,40-552,42); use=FStar.List.Tot.Base.fst(557,8-557,10)
            (not
             ;; def=FStar.List.Tot.Base.fst(552,40-552,42); use=FStar.List.Tot.Base.fst(557,8-557,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___215
               x_dbdf9845a0804ea5c0d36b308a693cbf_1
               x_3ca35961feb9b7eab8aadf98ccbe5577_3)))
            ;; def=FStar.List.Tot.Base.fst(552,40-552,42); use=FStar.List.Tot.Base.fst(557,8-557,10)
            (not
             ;; def=FStar.List.Tot.Base.fst(552,40-552,42); use=FStar.List.Tot.Base.fst(557,8-557,10)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___215
               x_dbdf9845a0804ea5c0d36b308a693cbf_1
               x_3ca35961feb9b7eab8aadf98ccbe5577_3))))
           label_2)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(557,2-559,48)
           (not
            ;; def=FStar.List.Tot.Base.fst(552,40-552,42); use=FStar.List.Tot.Base.fst(557,8-557,10)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___215
              x_dbdf9845a0804ea5c0d36b308a693cbf_1
              x_3ca35961feb9b7eab8aadf98ccbe5577_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(557,2-559,48)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(557,2-559,48)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1))
                  ;; def=FStar.List.Tot.Base.fst(552,40-559,10); use=FStar.List.Tot.Base.fst(557,8-559,10)
                  (=
                   x_3ca35961feb9b7eab8aadf98ccbe5577_3
                   (Prims.Cons uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1 @x2 @x3))
                  ;; def=FStar.List.Tot.Base.fst(559,14-559,21); use=FStar.List.Tot.Base.fst(559,14-559,21)
                  (not
                   ;; def=FStar.List.Tot.Base.fst(559,14-559,21); use=FStar.List.Tot.Base.fst(559,14-559,21)
                   (= x_3ca35961feb9b7eab8aadf98ccbe5577_2 @x3)))
                 ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(559,47-559,48)
                 (or
                  label_3
                  ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(559,47-559,48)
                  (Valid
                   ;; def=FStar.List.Tot.Base.fst(557,2-559,48); use=FStar.List.Tot.Base.fst(559,47-559,48)
                   (Prims.precedes
                    uu___215
                    uu___215
                    (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
                    (Prims.list uu___215 x_dbdf9845a0804ea5c0d36b308a693cbf_1)
                    @x3
                    x_3ca35961feb9b7eab8aadf98ccbe5577_3))))
                :qid @query.5)))
             :qid @query.4)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.strict_suffix_of, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
(push) ;; push{1
; universe local constant
(declare-fun uu___175 () Universe)
; a : Type (Type)
(declare-fun x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1 () Term)
; binder_x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
;;; Fact-ids: 
(assert
 (! (HasType x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1 (Tm_type uu___175))
  :named binder_x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1))
; p : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_00952edbda188be5f9e84ac22767673b_2 () Term)
; _: a -> prop
(declare-fun Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 (Universe) Term)
; kinding_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,37-565,21); use=FStar.List.Tot.Base.fst(565,8-565,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98))
  :named kinding_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,37-565,21); use=FStar.List.Tot.Base.fst(565,8-565,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98))
; interpretation_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,37-565,21); use=FStar.List.Tot.Base.fst(565,8-565,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(564,37-565,21); use=FStar.List.Tot.Base.fst(565,8-565,21)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_7210b35dd665fe0659b2ce3a94704d98))
; binder_x_00952edbda188be5f9e84ac22767673b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_00952edbda188be5f9e84ac22767673b_2
   (Tm_arrow_7210b35dd665fe0659b2ce3a94704d98 uu___175))
  :named binder_x_00952edbda188be5f9e84ac22767673b_2))
; l : Prims.list (x: a{p x}) (Prims.list (x: a{p x}))
(declare-fun x_8c031dcb80f84ef7bbe549d4935992bb_3 () Term)
(declare-fun Tm_refine_99e721bbdf6834d1758e15bb39b95973 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,51-564,61); use=FStar.List.Tot.Base.fst(565,8-565,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_99e721bbdf6834d1758e15bb39b95973))
  :named refinement_kinding_Tm_refine_99e721bbdf6834d1758e15bb39b95973))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,51-564,61); use=FStar.List.Tot.Base.fst(565,8-565,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u2))
     (and
      (HasTypeFuel @u0 @x1 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
      ;; def=FStar.List.Tot.Base.fst(564,56-564,59); use=FStar.List.Tot.Base.fst(565,8-565,18)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(564,56-564,59); use=FStar.List.Tot.Base.fst(565,8-565,18)
       (ApplyTT x_00952edbda188be5f9e84ac22767673b_2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u2)))
    :qid refinement_interpretation_Tm_refine_99e721bbdf6834d1758e15bb39b95973))
  :named refinement_interpretation_Tm_refine_99e721bbdf6834d1758e15bb39b95973))
; haseq for Tm_refine_99e721bbdf6834d1758e15bb39b95973
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,51-564,61); use=FStar.List.Tot.Base.fst(565,8-565,18)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u0)))
     (Valid (Prims.hasEq @u0 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u0))))
    :qid haseqTm_refine_99e721bbdf6834d1758e15bb39b95973))
  :named haseqTm_refine_99e721bbdf6834d1758e15bb39b95973))
; binder_x_8c031dcb80f84ef7bbe549d4935992bb_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_8c031dcb80f84ef7bbe549d4935992bb_3
   (Prims.list uu___175 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175)))
  :named binder_x_8c031dcb80f84ef7bbe549d4935992bb_3))




(declare-fun Tm_refine_75fea4fae322c3bf1342168b4c543282 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(566,4-568,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_75fea4fae322c3bf1342168b4c543282))
  :named refinement_kinding_Tm_refine_75fea4fae322c3bf1342168b4c543282))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(566,4-568,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
      ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(566,4-568,33)
      ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(566,4-568,33)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(566,4-568,33)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
        (Prims.list @u2 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 @u2))
        @x1
        x_8c031dcb80f84ef7bbe549d4935992bb_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_75fea4fae322c3bf1342168b4c543282))
  :named refinement_interpretation_Tm_refine_75fea4fae322c3bf1342168b4c543282))
; haseq for Tm_refine_75fea4fae322c3bf1342168b4c543282
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(566,4-568,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq @u0 (Prims.list @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u0 @x1 @x2))))
    :qid haseqTm_refine_75fea4fae322c3bf1342168b4c543282))
  :named haseqTm_refine_75fea4fae322c3bf1342168b4c543282))
(declare-fun FStar.List.Tot.Base.list_unref (Universe Term Term Term) Term)





; _: _: list (x: a{p x}) {_ << l} -> list a
(declare-fun Tm_arrow_96ea57863b72af4c7ae391e47110de0c (Universe) Term)
; kinding_Tm_arrow_96ea57863b72af4c7ae391e47110de0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,18-568,33); use=FStar.List.Tot.Base.fst(564,32-568,33)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_96ea57863b72af4c7ae391e47110de0c))
  :named kinding_Tm_arrow_96ea57863b72af4c7ae391e47110de0c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,18-568,33); use=FStar.List.Tot.Base.fst(564,32-568,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_96ea57863b72af4c7ae391e47110de0c))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_96ea57863b72af4c7ae391e47110de0c))
; interpretation_Tm_arrow_96ea57863b72af4c7ae391e47110de0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(564,18-568,33); use=FStar.List.Tot.Base.fst(564,32-568,33)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(564,18-568,33); use=FStar.List.Tot.Base.fst(564,32-568,33)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x4 (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u1 @x3 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_96ea57863b72af4c7ae391e47110de0c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(564,18-568,33); use=FStar.List.Tot.Base.fst(564,32-568,33)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_96ea57863b72af4c7ae391e47110de0c.2))
      ;; def=FStar.List.Tot.Base.fst(564,18-568,33); use=FStar.List.Tot.Base.fst(564,32-568,33)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_96ea57863b72af4c7ae391e47110de0c.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_96ea57863b72af4c7ae391e47110de0c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_96ea57863b72af4c7ae391e47110de0c))
(declare-fun FStar.List.Tot.Base.list_unref@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(565,8-565,18); use=FStar.List.Tot.Base.fst(565,8-565,18)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(565,8-565,18); use=FStar.List.Tot.Base.fst(565,8-565,18)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.list_unref@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.list_unref @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.list_unref@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.list_unref @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.list_unref.1))
    :pattern ((FStar.List.Tot.Base.list_unref@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.list_unref))
  :named token_correspondence_FStar.List.Tot.Base.list_unref))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(565,8-565,18); use=FStar.List.Tot.Base.fst(565,8-565,18)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Base.list_unref@tok @u0)
     (Tm_arrow_96ea57863b72af4c7ae391e47110de0c @u0))
    :pattern ((FStar.List.Tot.Base.list_unref@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.list_unref))
  :named function_token_typing_FStar.List.Tot.Base.list_unref))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(565,8-565,18); use=FStar.List.Tot.Base.fst(565,8-565,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Tm_refine_75fea4fae322c3bf1342168b4c543282 @u0 @x2 @x1)))
     (HasType (FStar.List.Tot.Base.list_unref @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.list_unref @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.list_unref))
  :named typing_FStar.List.Tot.Base.list_unref))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; Encoding query formula : forall (k: Prims.pure_post (Prims.list a)).
;   (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: x: a{p x}) (b: Prims.list (x: a{p x})). l == b :: b ==> b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_unref’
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
       (HasType
        @x0
        (Prims.pure_post uu___175 (Prims.list uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(566,4-568,33)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(566,4-568,33)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(566,4-568,33)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(566,4-568,33)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(565,25-565,26); use=FStar.List.Tot.Base.fst(566,10-566,11)
        (and
         ;; def=FStar.List.Tot.Base.fst(565,25-565,26); use=FStar.List.Tot.Base.fst(566,10-566,11)
         (not
          ;; def=FStar.List.Tot.Base.fst(565,25-565,26); use=FStar.List.Tot.Base.fst(566,10-566,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___175
            (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175)
            x_8c031dcb80f84ef7bbe549d4935992bb_3)))
         ;; def=FStar.List.Tot.Base.fst(565,25-565,26); use=FStar.List.Tot.Base.fst(566,10-566,11)
         (not
          ;; def=FStar.List.Tot.Base.fst(565,25-565,26); use=FStar.List.Tot.Base.fst(566,10-566,11)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___175
            (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175)
            x_8c031dcb80f84ef7bbe549d4935992bb_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(566,4-568,33)
        (not
         ;; def=FStar.List.Tot.Base.fst(565,25-565,26); use=FStar.List.Tot.Base.fst(566,10-566,11)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___175
           (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175)
           x_8c031dcb80f84ef7bbe549d4935992bb_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(566,4-568,33)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(566,4-568,33)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (Prims.list uu___175 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175)))
               ;; def=FStar.List.Tot.Base.fst(565,25-568,11); use=FStar.List.Tot.Base.fst(566,10-568,11)
               (=
                x_8c031dcb80f84ef7bbe549d4935992bb_3
                (Prims.Cons uu___175 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175) @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(568,31-568,33)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(568,31-568,33)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(566,4-568,33); use=FStar.List.Tot.Base.fst(568,31-568,33)
                (Prims.precedes
                 uu___175
                 uu___175
                 (Prims.list uu___175 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175))
                 (Prims.list uu___175 (Tm_refine_99e721bbdf6834d1758e15bb39b95973 uu___175))
                 @x2
                 x_8c031dcb80f84ef7bbe549d4935992bb_3))))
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

; QUERY ID: (FStar.List.Tot.Base.list_unref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.index (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.index.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-570,45)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-570,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-570,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-570,45)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(571,2-571,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
  :named refinement_kinding_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(571,2-571,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(571,13-571,24)
      (BoxBool_proj_0 (FStar.List.Tot.Base.for_all U_zero @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
  :named refinement_interpretation_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
; haseq for Tm_refine_46f98f7b530379416f3f70de0e0cb5b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(571,2-571,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1))))
    :qid haseqTm_refine_46f98f7b530379416f3f70de0e0cb5b7))
  :named haseqTm_refine_46f98f7b530379416f3f70de0e0cb5b7))
(declare-fun Tm_refine_2cddde31a57f64f30b0179388dd01bfb (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(572,15-572,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named refinement_kinding_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(572,15-572,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.List.Tot.Base.fst(572,21-572,24); use=FStar.List.Tot.Base.fst(572,21-572,24)
      (BoxBool_proj_0 (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named refinement_interpretation_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
; haseq for Tm_refine_2cddde31a57f64f30b0179388dd01bfb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(572,15-572,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1))))
    :qid haseqTm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named haseqTm_refine_2cddde31a57f64f30b0179388dd01bfb))

(declare-fun Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(574,12-574,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named refinement_kinding_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(574,12-574,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,12-574,13)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,12-574,13)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x2) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named refinement_interpretation_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
; haseq for Tm_refine_fab9283d71e33b56dd347b1d8d4f1381
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(574,12-574,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named haseqTm_refine_fab9283d71e33b56dd347b1d8d4f1381))






; Encoding query formula : forall (a: Prims.eqtype)
;   (p: (_: a -> Prims.bool))
;   (l: Prims.list a {FStar.List.Tot.Base.for_all p l}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l': Prims.list (x: a{p x})).
;     Prims.hasEq Prims.nat /\
;     (FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' ==>
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;           (i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;             i < FStar.List.Tot.Base.length l) /\
;           (forall (any_result:
;               i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.List.Tot.Base.index l i == any_result ==>
;                   i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;                   i < FStar.List.Tot.Base.length l'))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.List.Tot.Base.list_refb’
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
   ;; def=FStar.List.Tot.Base.fst(570,0-574,65); use=FStar.List.Tot.Base.fst(570,0-574,65)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
       (HasType @x2 (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1)))
      ;; def=FStar.List.Tot.Base.fst(570,18-574,65); use=FStar.List.Tot.Base.fst(570,18-574,65)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.list U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x1 @x0)))
         ;; def=FStar.List.Tot.Base.fst(73,27-574,62); use=FStar.List.Tot.Base.fst(573,4-574,62)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(573,4-573,10)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(573,4-573,10)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(573,4-573,10)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(573,4-573,24)
           (=
            (FStar.List.Tot.Base.length U_zero @x0 @x2)
            (FStar.List.Tot.Base.length
             U_zero
             (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x1 @x0)
             @x3))
           ;; def=FStar.List.Tot.Base.fst(573,4-574,62); use=FStar.List.Tot.Base.fst(573,4-574,62)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x2 @x1 @x3))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(574,4-574,62)
              (and
               (implies
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
                (and
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
                 (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)))
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
                 (<
                  (BoxInt_proj_0 @x4)
                  (BoxInt_proj_0
                   (FStar.List.Tot.Base.length
                    U_zero
                    (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x1 @x0)
                    @x3))))
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
                (or
                 label_2
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
                 (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(574,4-574,62)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x2 @x1 @x3))
                   ;; def=FStar.List.Tot.Base.fst(89,34-574,13); use=FStar.List.Tot.Base.fst(574,4-574,62)
                   (= @x4 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(574,4-574,62)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 @x0)
                      ;; def=FStar.List.Tot.Base.fst(574,4-574,62); use=FStar.List.Tot.Base.fst(574,4-574,62)
                      (= (FStar.List.Tot.Base.index U_zero @x0 @x2 @x4) @x6)
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,60-574,61)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)))
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,60-574,61)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x1 @x0)
                         @x3))))
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,60-574,61)
                     (or
                      label_3
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,60-574,61)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x1 @x0)
                         @x3)))))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2)))))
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

; QUERY ID: (FStar.List.Tot.Base.list_refb, 1)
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
; p : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_b30313af1883fa3dac9793c844f68f3f_1 () Term)
; _: a -> bool
(declare-fun Tm_arrow_7326250d08c73a7388961066f97746aa () Term)
; kinding_Tm_arrow_7326250d08c73a7388961066f97746aa
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_7326250d08c73a7388961066f97746aa (Tm_type U_zero))
  :named kinding_Tm_arrow_7326250d08c73a7388961066f97746aa))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_7326250d08c73a7388961066f97746aa)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_7326250d08c73a7388961066f97746aa))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_7326250d08c73a7388961066f97746aa))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_7326250d08c73a7388961066f97746aa))
; interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7326250d08c73a7388961066f97746aa)
     (and
      ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
         (HasType (ApplyTT @x0 @x1) Prims.bool))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7326250d08c73a7388961066f97746aa))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa))
; binder_x_b30313af1883fa3dac9793c844f68f3f_1
;;; Fact-ids: 
(assert
 (! (HasType x_b30313af1883fa3dac9793c844f68f3f_1 Tm_arrow_7326250d08c73a7388961066f97746aa)
  :named binder_x_b30313af1883fa3dac9793c844f68f3f_1))
; l : l: Prims.list a {FStar.List.Tot.Base.for_all p l} (l: Prims.list a {FStar.List.Tot.Base.for_all p l})
(declare-fun x_733563b15d6a708d3191a935886cd776_2 () Term)
(declare-fun Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (BoxBool_proj_0
       (FStar.List.Tot.Base.for_all
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_b30313af1883fa3dac9793c844f68f3f_1
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6))
    :qid refinement_interpretation_Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6))
  :named refinement_interpretation_Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6))
; haseq for Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6))
; binder_x_733563b15d6a708d3191a935886cd776_2
;;; Fact-ids: 
(assert
 (! (HasType x_733563b15d6a708d3191a935886cd776_2 Tm_refine_2a51cc82c10ca79bc5153a5c4b3cdfe6)
  :named binder_x_733563b15d6a708d3191a935886cd776_2))
; _: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-575,17)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(570,16-570,45); use=FStar.List.Tot.Base.fst(570,32-575,17)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_refine_204b08818b9f53f504c16e515b1a83f2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_204b08818b9f53f504c16e515b1a83f2))
  :named refinement_kinding_Tm_refine_204b08818b9f53f504c16e515b1a83f2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (BoxBool_proj_0 (FStar.List.Tot.Base.for_all U_zero @x2 @x3 @x1))
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
      (or
       ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
       (and
        ;; def=FStar.List.Tot.Base.fst(570,16-575,20); use=FStar.List.Tot.Base.fst(570,16-575,20)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(570,16-575,20); use=FStar.List.Tot.Base.fst(570,16-575,20)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (Prims.precedes
          U_zero
          U_zero
          (Prims.list U_zero @x2)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1
          x_733563b15d6a708d3191a935886cd776_2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_204b08818b9f53f504c16e515b1a83f2))
  :named refinement_interpretation_Tm_refine_204b08818b9f53f504c16e515b1a83f2))
; haseq for Tm_refine_204b08818b9f53f504c16e515b1a83f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x0 @x1))))
    :qid haseqTm_refine_204b08818b9f53f504c16e515b1a83f2))
  :named haseqTm_refine_204b08818b9f53f504c16e515b1a83f2))
(declare-fun FStar.List.Tot.Base.list_refb (Term Term Term) Term)


(declare-fun Tm_refine_2cddde31a57f64f30b0179388dd01bfb (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named refinement_kinding_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.List.Tot.Base.fst(572,21-572,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (BoxBool_proj_0 (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named refinement_interpretation_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
; haseq for Tm_refine_2cddde31a57f64f30b0179388dd01bfb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1))))
    :qid haseqTm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named haseqTm_refine_2cddde31a57f64f30b0179388dd01bfb))


(declare-fun Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named refinement_kinding_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x2) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named refinement_interpretation_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
; haseq for Tm_refine_fab9283d71e33b56dd347b1d8d4f1381
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named haseqTm_refine_fab9283d71e33b56dd347b1d8d4f1381))

(declare-fun Tm_refine_82bc20aa0d2b55f029a173672b375f95 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_82bc20aa0d2b55f029a173672b375f95))
  :named refinement_kinding_Tm_refine_82bc20aa0d2b55f029a173672b375f95))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x2)))
      ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (=
       (FStar.List.Tot.Base.length U_zero @x2 @x3)
       (FStar.List.Tot.Base.length U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x2) @x1))
      ;; def=FStar.List.Tot.Base.fst(574,4-574,62); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x1))
         ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(575,8-575,17)
         (=
          (FStar.List.Tot.Base.index U_zero @x2 @x3 @x5)
          (FStar.List.Tot.Base.index
           U_zero
           (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x2)
           @x1
           @x5)))
        :pattern ((FStar.List.Tot.Base.index.fuel_instrumented ZFuel U_zero @x2 @x3 @x5))
        :qid refinement_interpretation_Tm_refine_82bc20aa0d2b55f029a173672b375f95.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_82bc20aa0d2b55f029a173672b375f95))
  :named refinement_interpretation_Tm_refine_82bc20aa0d2b55f029a173672b375f95))
; haseq for Tm_refine_82bc20aa0d2b55f029a173672b375f95
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq U_zero (Prims.list U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x0 @x1 @x2))))
    :qid haseqTm_refine_82bc20aa0d2b55f029a173672b375f95))
  :named haseqTm_refine_82bc20aa0d2b55f029a173672b375f95))
; l: (l: list a {for_all p l}){a << a \/ a === a /\ l << l}   -> l':     list (x: a{p x})       { length l = length l' /\         (forall (i: nat{i < length l /\ i < length l'}). {:pattern index l i} index l i = index l' i         ) }
(declare-fun Tm_arrow_49090e41b3984118f731ad4cef46cd49 () Term)
; kinding_Tm_arrow_49090e41b3984118f731ad4cef46cd49
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_49090e41b3984118f731ad4cef46cd49 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_49090e41b3984118f731ad4cef46cd49))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_49090e41b3984118f731ad4cef46cd49)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_49090e41b3984118f731ad4cef46cd49))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_49090e41b3984118f731ad4cef46cd49))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_49090e41b3984118f731ad4cef46cd49))
; interpretation_Tm_arrow_49090e41b3984118f731ad4cef46cd49
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_49090e41b3984118f731ad4cef46cd49)
     (and
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
          (HasType @x3 (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_49090e41b3984118f731ad4cef46cd49.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_49090e41b3984118f731ad4cef46cd49.2))
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(570,16-578,12)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_49090e41b3984118f731ad4cef46cd49.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_49090e41b3984118f731ad4cef46cd49))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_49090e41b3984118f731ad4cef46cd49))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_49090e41b3984118f731ad4cef46cd49))
(declare-fun FStar.List.Tot.Base.list_refb@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.list_refb@tok @x0) @x1) @x2)
     (FStar.List.Tot.Base.list_refb @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.list_refb@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.List.Tot.Base.list_refb))
  :named token_correspondence_FStar.List.Tot.Base.list_refb))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.List.Tot.Base.list_refb@tok Tm_arrow_49090e41b3984118f731ad4cef46cd49))
     ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.list_refb@tok @x1) @x2) @x3)
        (FStar.List.Tot.Base.list_refb @x1 @x2 @x3))
       :pattern ((FStar.List.Tot.Base.list_refb @x1 @x2 @x3))
       :qid function_token_typing_FStar.List.Tot.Base.list_refb.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.list_refb@tok))
    :qid function_token_typing_FStar.List.Tot.Base.list_refb))
  :named function_token_typing_FStar.List.Tot.Base.list_refb))






; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
      (HasType @x2 (Tm_refine_204b08818b9f53f504c16e515b1a83f2 @x0 @x1)))
     (HasType
      (FStar.List.Tot.Base.list_refb @x0 @x1 @x2)
      (Tm_refine_82bc20aa0d2b55f029a173672b375f95 @x0 @x2 @x1)))
    :pattern ((FStar.List.Tot.Base.list_refb @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.list_refb))
  :named typing_FStar.List.Tot.Base.list_refb))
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
(declare-fun Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f)
     (and
      (HasTypeFuel @u0 @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
      ;; def=FStar.List.Tot.Base.fst(572,21-572,24); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (BoxBool_proj_0 (ApplyTT x_b30313af1883fa3dac9793c844f68f3f_1 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
    :qid refinement_interpretation_Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
  :named refinement_interpretation_Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
; haseq for Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
   (Valid (Prims.hasEq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
  :named haseqTm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))

(declare-fun Tm_refine_bf3aa547443394d3f17838f6c30aa96c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bf3aa547443394d3f17838f6c30aa96c))
  :named refinement_kinding_Tm_refine_bf3aa547443394d3f17838f6c30aa96c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_733563b15d6a708d3191a935886cd776_2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x2)))
    :qid refinement_interpretation_Tm_refine_bf3aa547443394d3f17838f6c30aa96c))
  :named refinement_interpretation_Tm_refine_bf3aa547443394d3f17838f6c30aa96c))
; haseq for Tm_refine_bf3aa547443394d3f17838f6c30aa96c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x0))))
    :qid haseqTm_refine_bf3aa547443394d3f17838f6c30aa96c))
  :named haseqTm_refine_bf3aa547443394d3f17838f6c30aa96c))











(declare-fun Tm_refine_444ae267ccff585cfada7a4285a6b723 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_444ae267ccff585cfada7a4285a6b723 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_444ae267ccff585cfada7a4285a6b723))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_444ae267ccff585cfada7a4285a6b723)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
      ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (=
       (FStar.List.Tot.Base.length
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_733563b15d6a708d3191a935886cd776_2)
       (FStar.List.Tot.Base.length U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x1))
      ;; def=FStar.List.Tot.Base.fst(574,4-574,62); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x1))
         ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (=
          (FStar.List.Tot.Base.index
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_733563b15d6a708d3191a935886cd776_2
           @x2)
          (FStar.List.Tot.Base.index U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x1 @x2)))
        :pattern
         ((FStar.List.Tot.Base.index.fuel_instrumented
           ZFuel
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_733563b15d6a708d3191a935886cd776_2
           @x2))
        :qid refinement_interpretation_Tm_refine_444ae267ccff585cfada7a4285a6b723.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_444ae267ccff585cfada7a4285a6b723))
    :qid refinement_interpretation_Tm_refine_444ae267ccff585cfada7a4285a6b723))
  :named refinement_interpretation_Tm_refine_444ae267ccff585cfada7a4285a6b723))
; haseq for Tm_refine_444ae267ccff585cfada7a4285a6b723
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_444ae267ccff585cfada7a4285a6b723))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))))
  :named haseqTm_refine_444ae267ccff585cfada7a4285a6b723))



(declare-fun Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d))
  :named refinement_kinding_Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d))
  :named refinement_interpretation_Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d))
; haseq for Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x0 @x1))))
    :qid haseqTm_refine_03bd000ae60500a31dfe2fedcf65ac2d))
  :named haseqTm_refine_03bd000ae60500a31dfe2fedcf65ac2d))

(declare-fun Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9))
  :named refinement_kinding_Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
      ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (=
       (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)
       (FStar.List.Tot.Base.length U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x1))
      ;; def=FStar.List.Tot.Base.fst(574,4-574,62); use=FStar.List.Tot.Base.fst(576,2-578,12)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_03bd000ae60500a31dfe2fedcf65ac2d @x2 @x1))
         ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (=
          (FStar.List.Tot.Base.index U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)
          (FStar.List.Tot.Base.index U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x1 @x3)))
        :pattern
         ((FStar.List.Tot.Base.index.fuel_instrumented
           ZFuel
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x2
           @x3))
        :qid refinement_interpretation_Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x2)))
    :qid refinement_interpretation_Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9))
  :named refinement_interpretation_Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9))
; haseq for Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,6-574,65); use=FStar.List.Tot.Base.fst(576,2-578,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x0))))
    :qid haseqTm_refine_1247199aacef9c45e5c4c3b1b4c108e9))
  :named haseqTm_refine_1247199aacef9c45e5c4c3b1b4c108e9))











(declare-fun Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(577,16-577,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88))
  :named refinement_kinding_Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(577,16-577,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(577,16-577,40)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_733563b15d6a708d3191a935886cd776_2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(577,16-577,40)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
         (Prims.Cons
          U_zero
          Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
          @x2
          (FStar.List.Tot.Base.list_refb
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b30313af1883fa3dac9793c844f68f3f_1
           @x3)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88))
  :named refinement_interpretation_Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88))
; haseq for Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(577,16-577,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x0 @x1))))
    :qid haseqTm_refine_cf3b21647c0ad2dfafb8d036bab78f88))
  :named haseqTm_refine_cf3b21647c0ad2dfafb8d036bab78f88))







(declare-fun Tm_refine_1c9d1b1bf10292b77e2295019f69a740 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_1c9d1b1bf10292b77e2295019f69a740 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1c9d1b1bf10292b77e2295019f69a740))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(578,10-578,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1c9d1b1bf10292b77e2295019f69a740)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(578,10-578,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_733563b15d6a708d3191a935886cd776_2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(578,10-578,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
         (Prims.Nil U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1c9d1b1bf10292b77e2295019f69a740))
    :qid refinement_interpretation_Tm_refine_1c9d1b1bf10292b77e2295019f69a740))
  :named refinement_interpretation_Tm_refine_1c9d1b1bf10292b77e2295019f69a740))
; haseq for Tm_refine_1c9d1b1bf10292b77e2295019f69a740
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1c9d1b1bf10292b77e2295019f69a740))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_1c9d1b1bf10292b77e2295019f69a740))








; Encoding query formula : (forall (l': Prims.list (x: a{p x})).
;     Prims.hasEq Prims.nat /\
;     (FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' ==>
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;           (i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;             i < FStar.List.Tot.Base.length l) /\
;           (forall (any_result:
;               i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.List.Tot.Base.index l i == any_result ==>
;                   i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;                   i < FStar.List.Tot.Base.length l'))))) /\
; (forall (k:
;     Prims.pure_post (l':
;         Prims.list (x: a{p x})
;           { FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' /\
;             (forall (i:
;                 Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;                 {:pattern FStar.List.Tot.Base.index l i}
;                 FStar.List.Tot.Base.index l i = FStar.List.Tot.Base.index l' i) })).
;     (forall (x:
;         l':
;         Prims.list (x: a{p x})
;           { FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' /\
;             (forall (i:
;                 Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;                 {:pattern FStar.List.Tot.Base.index l i}
;                 FStar.List.Tot.Base.index l i = FStar.List.Tot.Base.index l' i) }).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Cons? l) /\ ~(Nil? l) ==> Prims.l_False) /\
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         p b /\
;         (forall (any_result: a).
;             b == any_result ==>
;             FStar.List.Tot.Base.for_all p b /\ (a << a \/ b << l) /\
;             (forall (any_result: Prims.list a).
;                 b == any_result ==>
;                 (forall (any_result:
;                     l':
;                     Prims.list (x: a{p x})
;                       { FStar.List.Tot.Base.length b = FStar.List.Tot.Base.length l' /\
;                         (forall (i:
;                             Prims.nat
;                               { i < FStar.List.Tot.Base.length b /\
;                                 i < FStar.List.Tot.Base.length l' }).
;                             {:pattern FStar.List.Tot.Base.index b i}
;                             FStar.List.Tot.Base.index b i = FStar.List.Tot.Base.index l' i) }).
;                     FStar.List.Tot.Base.list_refb b == any_result ==>
;                     (forall (return_val:
;                         l':
;                         Prims.list (x: a{p x})
;                           { FStar.List.Tot.Base.length b = FStar.List.Tot.Base.length l' /\
;                             (forall (i:
;                                 Prims.nat
;                                   { i < FStar.List.Tot.Base.length b /\
;                                     i < FStar.List.Tot.Base.length l' }).
;                                 {:pattern FStar.List.Tot.Base.index b i}
;                                 FStar.List.Tot.Base.index b i = FStar.List.Tot.Base.index l' i) }).
;                         return_val == FStar.List.Tot.Base.list_refb b ==>
;                         FStar.List.Tot.Base.list_refb b == return_val ==>
;                         (forall (any_result: Prims.list (x: a{p x})).
;                             b :: FStar.List.Tot.Base.list_refb b == any_result ==>
;                             FStar.List.Tot.Base.length l =
;                             FStar.List.Tot.Base.length (b :: FStar.List.Tot.Base.list_refb b) /\
;                             (forall (i:
;                                 Prims.nat
;                                   { i < FStar.List.Tot.Base.length l /\
;                                     i <
;                                     FStar.List.Tot.Base.length (b :: FStar.List.Tot.Base.list_refb b
;                                       ) }).
;                                 {:pattern FStar.List.Tot.Base.index l i}
;                                 FStar.List.Tot.Base.index l i =
;                                 FStar.List.Tot.Base.index (b :: FStar.List.Tot.Base.list_refb b) i))
;                     ))))) /\
;     (~(Cons? l) ==>
;       l == [] ==>
;       FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length [] /\
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length []}).
;           {:pattern FStar.List.Tot.Base.index l i}
;           FStar.List.Tot.Base.index l i = FStar.List.Tot.Base.index [] i)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_refb’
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
   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
   (and
    ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Prims.list U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
       ;; def=FStar.List.Tot.Base.fst(73,27-575,17); use=FStar.List.Tot.Base.fst(576,2-578,12)
       (and
        ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(575,8-575,17)
        (or
         label_1
         ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (Valid
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(576,2-578,12)
          (Prims.hasEq U_zero Prims.nat)))
        (implies
         ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (=
          (FStar.List.Tot.Base.length
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_733563b15d6a708d3191a935886cd776_2)
          (FStar.List.Tot.Base.length U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x0))
         ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x0))
            ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
            (and
             (implies
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
              (and
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
               (<
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_733563b15d6a708d3191a935886cd776_2)))
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
               (<
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f @x0))))
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
               (<
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_733563b15d6a708d3191a935886cd776_2)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(576,2-578,12)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 (Tm_refine_bf3aa547443394d3f17838f6c30aa96c @x0))
                 ;; def=FStar.List.Tot.Base.fst(89,34-574,13); use=FStar.List.Tot.Base.fst(576,2-578,12)
                 (= @x1 @x2))
                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(576,2-578,12)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                    ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(576,2-578,12)
                    (=
                     (FStar.List.Tot.Base.index
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_733563b15d6a708d3191a935886cd776_2
                      @x1)
                     @x3)
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
                    (<
                     (BoxInt_proj_0 @x1)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_733563b15d6a708d3191a935886cd776_2)))
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
                    (<
                     (BoxInt_proj_0 @x1)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       U_zero
                       Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                       @x0))))
                   ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,60-574,61)
                   (or
                    label_3
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(576,2-578,12)
                    (<
                     (BoxInt_proj_0 @x1)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       U_zero
                       Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                       @x0)))))
                  :qid @query.3)))
               :qid @query.2))))
           :qid @query.1)))))
      :qid @query))
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Tm_refine_444ae267ccff585cfada7a4285a6b723))
        ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(576,2-578,12)
        (forall ((@x1 Term))
         (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
          (Valid
           ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
           (ApplyTT @x0 @x1))
          :pattern ((ApplyTT @x0 @x1))
          :qid @query.5)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
       (and
        (implies
         ;; def=FStar.List.Tot.Base.fst(575,24-575,25); use=FStar.List.Tot.Base.fst(576,8-576,9)
         (and
          ;; def=FStar.List.Tot.Base.fst(575,24-575,25); use=FStar.List.Tot.Base.fst(576,8-576,9)
          (not
           ;; def=FStar.List.Tot.Base.fst(575,24-575,25); use=FStar.List.Tot.Base.fst(576,8-576,9)
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_733563b15d6a708d3191a935886cd776_2)))
          ;; def=FStar.List.Tot.Base.fst(575,24-575,25); use=FStar.List.Tot.Base.fst(576,8-576,9)
          (not
           ;; def=FStar.List.Tot.Base.fst(575,24-575,25); use=FStar.List.Tot.Base.fst(576,8-576,9)
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_733563b15d6a708d3191a935886cd776_2))))
         label_4)
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(576,2-578,12)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(576,2-578,12)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(575,24-577,12); use=FStar.List.Tot.Base.fst(576,8-577,12)
               (=
                x_733563b15d6a708d3191a935886cd776_2
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
              (and
               ;; def=FStar.List.Tot.Base.fst(572,21-572,24); use=FStar.List.Tot.Base.fst(577,16-577,18)
               (or
                label_5
                ;; def=FStar.List.Tot.Base.fst(572,21-572,24); use=FStar.List.Tot.Base.fst(577,16-577,18)
                (BoxBool_proj_0 (ApplyTT x_b30313af1883fa3dac9793c844f68f3f_1 @x1)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(576,2-578,12)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                   ;; def=Prims.fst(578,11-578,13); use=FStar.List.Tot.Base.fst(576,2-578,12)
                   (= @x1 @x3))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(576,2-578,12)
                  (and
                   ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(577,38-577,40)
                   (or
                    label_6
                    ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(577,38-577,40)
                    (BoxBool_proj_0
                     (FStar.List.Tot.Base.for_all
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_b30313af1883fa3dac9793c844f68f3f_1
                      @x2)))
                   ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(577,38-577,40)
                   (or
                    label_7
                    ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(577,38-577,40)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(577,38-577,40)
                     (Prims.precedes
                      (U_succ U_zero)
                      (U_succ U_zero)
                      Prims.eqtype
                      Prims.eqtype
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_9cd1733a5204f989dbb2f01d5984df93_0))
                    ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(577,38-577,40)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(577,38-577,40)
                     (Prims.precedes
                      U_zero
                      U_zero
                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                      @x2
                      x_733563b15d6a708d3191a935886cd776_2)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(576,2-578,12)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                       ;; def=FStar.List.Tot.Base.fst(571,2-577,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
                       (= @x2 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(576,2-578,12)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x2))
                          ;; def=FStar.List.Tot.Base.fst(572,6-577,40); use=FStar.List.Tot.Base.fst(577,22-577,40)
                          (=
                           (FStar.List.Tot.Base.list_refb
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_b30313af1883fa3dac9793c844f68f3f_1
                            @x2)
                           @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(576,2-578,12)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Tm_refine_1247199aacef9c45e5c4c3b1b4c108e9 @x2))
                             ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(576,2-578,12)
                             (=
                              @x6
                              (FStar.List.Tot.Base.list_refb
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_b30313af1883fa3dac9793c844f68f3f_1
                               @x2))
                             ;; def=Prims.fst(578,20-578,22); use=FStar.List.Tot.Base.fst(576,2-578,12)
                             (=
                              (FStar.List.Tot.Base.list_refb
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_b30313af1883fa3dac9793c844f68f3f_1
                               @x2)
                              @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(576,2-578,12)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.list U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))
                                ;; def=FStar.List.Tot.Base.fst(572,6-577,40); use=FStar.List.Tot.Base.fst(576,2-578,12)
                                (=
                                 (Prims.Cons
                                  U_zero
                                  Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                                  @x1
                                  (FStar.List.Tot.Base.list_refb
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_b30313af1883fa3dac9793c844f68f3f_1
                                   @x2))
                                 @x7))
                               ;; def=FStar.List.Tot.Base.fst(573,4-574,62); use=FStar.List.Tot.Base.fst(577,16-577,40)
                               (and
                                ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(577,16-577,40)
                                (or
                                 label_8
                                 ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(577,16-577,40)
                                 (=
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_733563b15d6a708d3191a935886cd776_2)
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                                   (Prims.Cons
                                    U_zero
                                    Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                                    @x1
                                    (FStar.List.Tot.Base.list_refb
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_b30313af1883fa3dac9793c844f68f3f_1
                                     @x2)))))
                                ;; def=FStar.List.Tot.Base.fst(574,4-574,62); use=FStar.List.Tot.Base.fst(577,16-577,40)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 (Tm_refine_cf3b21647c0ad2dfafb8d036bab78f88 @x1 @x2))
                                   ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(577,16-577,40)
                                   (or
                                    label_9
                                    ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(577,16-577,40)
                                    (=
                                     (FStar.List.Tot.Base.index
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_733563b15d6a708d3191a935886cd776_2
                                      @x8)
                                     (FStar.List.Tot.Base.index
                                      U_zero
                                      Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                                      (Prims.Cons
                                       U_zero
                                       Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                                       @x1
                                       (FStar.List.Tot.Base.list_refb
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_b30313af1883fa3dac9793c844f68f3f_1
                                        @x2))
                                      @x8))))
                                  :pattern
                                   ((FStar.List.Tot.Base.index.fuel_instrumented
                                     ZFuel
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_733563b15d6a708d3191a935886cd776_2
                                     @x8))
                                  :qid @query.13))))
                              :qid @query.12)))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.9))))
                 :qid @query.8))))
             :qid @query.7)))
          :qid @query.6))
        (implies
         ;; def=Prims.fst(355,18-355,39); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (and
          ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(576,2-578,12)
          (not
           ;; def=FStar.List.Tot.Base.fst(575,24-575,25); use=FStar.List.Tot.Base.fst(576,8-576,9)
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_733563b15d6a708d3191a935886cd776_2)))
          ;; def=FStar.List.Tot.Base.fst(575,24-578,6); use=FStar.List.Tot.Base.fst(576,8-578,6)
          (=
           x_733563b15d6a708d3191a935886cd776_2
           (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
         ;; def=FStar.List.Tot.Base.fst(573,4-574,62); use=FStar.List.Tot.Base.fst(578,10-578,12)
         (and
          ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(578,10-578,12)
          (or
           label_10
           ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(578,10-578,12)
           (=
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_733563b15d6a708d3191a935886cd776_2)
            (FStar.List.Tot.Base.length
             U_zero
             Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
             (Prims.Nil U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f))))
          ;; def=FStar.List.Tot.Base.fst(574,4-574,62); use=FStar.List.Tot.Base.fst(578,10-578,12)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 Tm_refine_1c9d1b1bf10292b77e2295019f69a740)
             ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(578,10-578,12)
             (or
              label_11
              ;; def=FStar.List.Tot.Base.fst(574,39-574,61); use=FStar.List.Tot.Base.fst(578,10-578,12)
              (=
               (FStar.List.Tot.Base.index
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_733563b15d6a708d3191a935886cd776_2
                @x1)
               (FStar.List.Tot.Base.index
                U_zero
                Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f
                (Prims.Nil U_zero Tm_refine_b8b77a8e463f18ad4c5793b3d9ec961f)
                @x1))))
            :pattern
             ((FStar.List.Tot.Base.index.fuel_instrumented
               ZFuel
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_733563b15d6a708d3191a935886cd776_2
               @x1))
            :qid @query.14))))))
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

; QUERY ID: (FStar.List.Tot.Base.list_refb, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
  :named refinement_kinding_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (BoxBool_proj_0 (FStar.List.Tot.Base.for_all U_zero @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
  :named refinement_interpretation_Tm_refine_46f98f7b530379416f3f70de0e0cb5b7))
; haseq for Tm_refine_46f98f7b530379416f3f70de0e0cb5b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(571,2-571,26); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1))))
    :qid haseqTm_refine_46f98f7b530379416f3f70de0e0cb5b7))
  :named haseqTm_refine_46f98f7b530379416f3f70de0e0cb5b7))

(declare-fun Tm_refine_87e7f99b6e54f423863279f588bd5a12 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_87e7f99b6e54f423863279f588bd5a12))
  :named refinement_kinding_Tm_refine_87e7f99b6e54f423863279f588bd5a12))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(571,13-571,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (BoxBool_proj_0 (FStar.List.Tot.Base.for_all U_zero @x2 @x3 @x1))
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
      (or
       ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
        (Prims.precedes (U_succ U_zero) (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x4))
       ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
       (and
        ;; def=FStar.List.Tot.Base.fst(570,16-575,20); use=FStar.List.Tot.Base.fst(575,0-578,12)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(570,16-575,20); use=FStar.List.Tot.Base.fst(575,0-578,12)
         (Prims.op_Equals_Equals_Equals (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x4))
        ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(576,2-578,12); use=FStar.List.Tot.Base.fst(576,2-578,12)
         (Prims.precedes U_zero U_zero (Prims.list U_zero @x2) (Prims.list U_zero @x4) @x1 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_87e7f99b6e54f423863279f588bd5a12))
  :named refinement_interpretation_Tm_refine_87e7f99b6e54f423863279f588bd5a12))
; haseq for Tm_refine_87e7f99b6e54f423863279f588bd5a12
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_87e7f99b6e54f423863279f588bd5a12))
  :named haseqTm_refine_87e7f99b6e54f423863279f588bd5a12))
(declare-fun Tm_refine_2cddde31a57f64f30b0179388dd01bfb (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named refinement_kinding_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.List.Tot.Base.fst(572,21-572,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (BoxBool_proj_0 (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named refinement_interpretation_Tm_refine_2cddde31a57f64f30b0179388dd01bfb))
; haseq for Tm_refine_2cddde31a57f64f30b0179388dd01bfb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(572,15-572,27); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x0 @x1))))
    :qid haseqTm_refine_2cddde31a57f64f30b0179388dd01bfb))
  :named haseqTm_refine_2cddde31a57f64f30b0179388dd01bfb))

(declare-fun Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named refinement_kinding_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x2) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named refinement_interpretation_Tm_refine_fab9283d71e33b56dd347b1d8d4f1381))
; haseq for Tm_refine_fab9283d71e33b56dd347b1d8d4f1381
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fab9283d71e33b56dd347b1d8d4f1381))
  :named haseqTm_refine_fab9283d71e33b56dd347b1d8d4f1381))






; Encoding query formula : forall (a: Prims.eqtype)
;   (p: (_: a -> Prims.bool))
;   (l: Prims.list a {FStar.List.Tot.Base.for_all p l})
;   (a: Prims.eqtype)
;   (p: (_: a -> Prims.bool))
;   (l: (l: Prims.list a {FStar.List.Tot.Base.for_all p l}){a << a \/ a === a /\ l << l}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l': Prims.list (x: a{p x})).
;     Prims.hasEq Prims.nat /\
;     (FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' ==>
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;           (i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;             i < FStar.List.Tot.Base.length l) /\
;           (forall (any_result:
;               i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.List.Tot.Base.index l i == any_result ==>
;                   i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;                   i < FStar.List.Tot.Base.length l'))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_refb’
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
   ;; def=FStar.List.Tot.Base.fst(575,0-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
       (HasType @x2 (Tm_refine_46f98f7b530379416f3f70de0e0cb5b7 @x0 @x1))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x3))
       (HasType @x5 (Tm_refine_87e7f99b6e54f423863279f588bd5a12 @x3 @x4 @x0 @x2)))
      ;; def=FStar.List.Tot.Base.fst(570,16-578,12); use=FStar.List.Tot.Base.fst(575,0-578,12)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Prims.list U_zero (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x3)))
         ;; def=FStar.List.Tot.Base.fst(73,27-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(575,8-575,17)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(575,8-575,17)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(575,8-575,17)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.List.Tot.Base.fst(573,4-573,24); use=FStar.List.Tot.Base.fst(575,8-575,17)
           (=
            (FStar.List.Tot.Base.length U_zero @x3 @x5)
            (FStar.List.Tot.Base.length
             U_zero
             (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x3)
             @x6))
           ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x3 @x5 @x4 @x6))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(575,8-575,17)
              (and
               (implies
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                (and
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                 (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x3 @x5)))
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                 (<
                  (BoxInt_proj_0 @x7)
                  (BoxInt_proj_0
                   (FStar.List.Tot.Base.length
                    U_zero
                    (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x3)
                    @x6))))
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,47-574,48)
                (or
                 label_2
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                 (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x3 @x5)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(575,8-575,17)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (Tm_refine_fab9283d71e33b56dd347b1d8d4f1381 @x3 @x5 @x4 @x6))
                   ;; def=FStar.List.Tot.Base.fst(89,34-574,13); use=FStar.List.Tot.Base.fst(575,8-575,17)
                   (= @x7 @x8))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(575,8-575,17)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 @x3)
                      ;; def=FStar.List.Tot.Base.fst(575,8-575,17); use=FStar.List.Tot.Base.fst(575,8-575,17)
                      (= (FStar.List.Tot.Base.index U_zero @x3 @x5 @x7) @x9)
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x3 @x5)))
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x3)
                         @x6))))
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(574,60-574,61)
                     (or
                      label_3
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(575,8-575,17)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_2cddde31a57f64f30b0179388dd01bfb @x4 @x3)
                         @x6)))))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2)))))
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

; QUERY ID: (FStar.List.Tot.Base.list_refb, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-580,44)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-580,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-580,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-580,44)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
(declare-fun Tm_refine_1678b5432c1100c8d0cc6a216230fe5a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(580,49-582,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
  :named refinement_kinding_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(580,49-582,1)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(581,2-581,46); use=FStar.List.Tot.Base.fst(581,2-581,46)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x2)
          ;; def=FStar.List.Tot.Base.fst(581,31-581,38); use=FStar.List.Tot.Base.fst(581,31-581,38)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x1)))
         ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(581,43-581,46)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(581,43-581,46)
          (ApplyTT @x3 @x4)))
        :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x2 @x4 @x1))
        :qid refinement_interpretation_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
  :named refinement_interpretation_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
; haseq for Tm_refine_1678b5432c1100c8d0cc6a216230fe5a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(580,49-582,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1))))
    :qid haseqTm_refine_1678b5432c1100c8d0cc6a216230fe5a))
  :named haseqTm_refine_1678b5432c1100c8d0cc6a216230fe5a))
(declare-fun Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(582,18-582,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(582,18-582,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(582,24-582,27)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(582,24-582,27)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; haseq for Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(582,18-582,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1))))
    :qid haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))

(declare-fun Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(584,12-584,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named refinement_kinding_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(584,12-584,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,12-584,13)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,12-584,13)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x2) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named refinement_interpretation_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
; haseq for Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(584,12-584,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named haseqTm_refine_3c1b29c09ebbdfc90a7954aefc735f26))






; Encoding query formula : forall (a: Prims.eqtype)
;   (p: (_: a -> Prims.prop))
;   (l:
;   Prims.list a
;     {forall (x: a). {:pattern FStar.List.Tot.Base.mem x l} FStar.List.Tot.Base.mem x l ==> p x}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l': Prims.list (x: a{p x})).
;     Prims.hasEq Prims.nat /\
;     (FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' ==>
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;           (i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;             i < FStar.List.Tot.Base.length l) /\
;           (forall (any_result:
;               i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.List.Tot.Base.index l i == any_result ==>
;                   i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;                   i < FStar.List.Tot.Base.length l'))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.List.Tot.Base.list_ref’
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
   ;; def=FStar.List.Tot.Base.fst(580,0-584,65); use=FStar.List.Tot.Base.fst(580,0-584,65)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
       (HasType @x2 (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1)))
      ;; def=FStar.List.Tot.Base.fst(580,17-584,65); use=FStar.List.Tot.Base.fst(580,17-584,65)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.list U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x1 @x0)))
         ;; def=FStar.List.Tot.Base.fst(73,27-584,62); use=FStar.List.Tot.Base.fst(583,4-584,62)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(583,4-583,10)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(583,4-583,10)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(583,4-583,10)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(583,4-583,24)
           (=
            (FStar.List.Tot.Base.length U_zero @x0 @x2)
            (FStar.List.Tot.Base.length
             U_zero
             (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x1 @x0)
             @x3))
           ;; def=FStar.List.Tot.Base.fst(583,4-584,62); use=FStar.List.Tot.Base.fst(583,4-584,62)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x2 @x1 @x3))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(584,4-584,62)
              (and
               (implies
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
                (and
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
                 (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)))
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
                 (<
                  (BoxInt_proj_0 @x4)
                  (BoxInt_proj_0
                   (FStar.List.Tot.Base.length
                    U_zero
                    (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x1 @x0)
                    @x3))))
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
                (or
                 label_2
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
                 (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(584,4-584,62)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x2 @x1 @x3))
                   ;; def=FStar.List.Tot.Base.fst(89,34-584,13); use=FStar.List.Tot.Base.fst(584,4-584,62)
                   (= @x4 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(584,4-584,62)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 @x0)
                      ;; def=FStar.List.Tot.Base.fst(584,4-584,62); use=FStar.List.Tot.Base.fst(584,4-584,62)
                      (= (FStar.List.Tot.Base.index U_zero @x0 @x2 @x4) @x6)
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,60-584,61)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)))
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,60-584,61)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x1 @x0)
                         @x3))))
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,60-584,61)
                     (or
                      label_3
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,60-584,61)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x1 @x0)
                         @x3)))))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2)))))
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

; QUERY ID: (FStar.List.Tot.Base.list_ref, 1)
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
; p : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_01db5dfcb4276399c52cb5e59433b781_1 () Term)
; _: a -> prop
(declare-fun Tm_arrow_ba4486298fe545bf3376b6c9246b5de2 () Term)
; kinding_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ba4486298fe545bf3376b6c9246b5de2 (Tm_type U_zero))
  :named kinding_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ba4486298fe545bf3376b6c9246b5de2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
; interpretation_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ba4486298fe545bf3376b6c9246b5de2)
     (and
      ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_ba4486298fe545bf3376b6c9246b5de2))
; binder_x_01db5dfcb4276399c52cb5e59433b781_1
;;; Fact-ids: 
(assert
 (! (HasType x_01db5dfcb4276399c52cb5e59433b781_1 Tm_arrow_ba4486298fe545bf3376b6c9246b5de2)
  :named binder_x_01db5dfcb4276399c52cb5e59433b781_1))
; l : l: Prims.list a {forall (x: a). {:pattern FStar.List.Tot.Base.mem x l} FStar.List.Tot.Base.mem x l ==> p x} (l: Prims.list a {forall (x: a). {:pattern FStar.List.Tot.Base.mem x l} FStar.List.Tot.Base.mem x l ==> p x})
(declare-fun x_82c44ef3b96280e42850e4871bbd814a_2 () Term)
(declare-fun Tm_refine_4d8d25068ade757c79ad579dabd0b06f () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4d8d25068ade757c79ad579dabd0b06f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4d8d25068ade757c79ad579dabd0b06f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4d8d25068ade757c79ad579dabd0b06f)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.List.Tot.Base.fst(581,2-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
          ;; def=FStar.List.Tot.Base.fst(581,31-581,38); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1)))
         ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (ApplyTT x_01db5dfcb4276399c52cb5e59433b781_1 @x2)))
        :pattern
         ((FStar.List.Tot.Base.mem.fuel_instrumented
           ZFuel
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x2
           @x1))
        :qid refinement_interpretation_Tm_refine_4d8d25068ade757c79ad579dabd0b06f.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4d8d25068ade757c79ad579dabd0b06f))
    :qid refinement_interpretation_Tm_refine_4d8d25068ade757c79ad579dabd0b06f))
  :named refinement_interpretation_Tm_refine_4d8d25068ade757c79ad579dabd0b06f))
; haseq for Tm_refine_4d8d25068ade757c79ad579dabd0b06f
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4d8d25068ade757c79ad579dabd0b06f))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_4d8d25068ade757c79ad579dabd0b06f))
; binder_x_82c44ef3b96280e42850e4871bbd814a_2
;;; Fact-ids: 
(assert
 (! (HasType x_82c44ef3b96280e42850e4871bbd814a_2 Tm_refine_4d8d25068ade757c79ad579dabd0b06f)
  :named binder_x_82c44ef3b96280e42850e4871bbd814a_2))
; _: a -> prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-585,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(580,15-580,44); use=FStar.List.Tot.Base.fst(580,31-585,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
(declare-fun Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557))
  :named refinement_kinding_Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(581,2-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x2)
          ;; def=FStar.List.Tot.Base.fst(581,31-581,38); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x1)))
         ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (ApplyTT @x3 @x4)))
        :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x2 @x4 @x1))
        :qid refinement_interpretation_Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557.1))
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
      (or
       ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
       (and
        ;; def=FStar.List.Tot.Base.fst(580,15-585,19); use=FStar.List.Tot.Base.fst(580,15-585,19)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(580,15-585,19); use=FStar.List.Tot.Base.fst(580,15-585,19)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (Prims.precedes
          U_zero
          U_zero
          (Prims.list U_zero @x2)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1
          x_82c44ef3b96280e42850e4871bbd814a_2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557))
  :named refinement_interpretation_Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557))
; haseq for Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x0 @x1))))
    :qid haseqTm_refine_5a8e5dc718b90b8ba1e9e16c146a4557))
  :named haseqTm_refine_5a8e5dc718b90b8ba1e9e16c146a4557))
(declare-fun FStar.List.Tot.Base.list_ref (Term Term Term) Term)


(declare-fun Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(585,8-585,16)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; haseq for Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1))))
    :qid haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))


(declare-fun Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named refinement_kinding_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x2) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named refinement_interpretation_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
; haseq for Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named haseqTm_refine_3c1b29c09ebbdfc90a7954aefc735f26))

(declare-fun Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bfea7641be0954a6932fc5763dc8e7d5))
  :named refinement_kinding_Tm_refine_bfea7641be0954a6932fc5763dc8e7d5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x2)))
      ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (=
       (FStar.List.Tot.Base.length U_zero @x2 @x3)
       (FStar.List.Tot.Base.length U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x2) @x1))
      ;; def=FStar.List.Tot.Base.fst(584,4-584,62); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x1))
         ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(585,8-585,16)
         (=
          (FStar.List.Tot.Base.index U_zero @x2 @x3 @x5)
          (FStar.List.Tot.Base.index
           U_zero
           (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x2)
           @x1
           @x5)))
        :pattern ((FStar.List.Tot.Base.index.fuel_instrumented ZFuel U_zero @x2 @x3 @x5))
        :qid refinement_interpretation_Tm_refine_bfea7641be0954a6932fc5763dc8e7d5.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bfea7641be0954a6932fc5763dc8e7d5))
  :named refinement_interpretation_Tm_refine_bfea7641be0954a6932fc5763dc8e7d5))
; haseq for Tm_refine_bfea7641be0954a6932fc5763dc8e7d5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq U_zero (Prims.list U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x0 @x1 @x2))))
    :qid haseqTm_refine_bfea7641be0954a6932fc5763dc8e7d5))
  :named haseqTm_refine_bfea7641be0954a6932fc5763dc8e7d5))
; l: (l: list a {forall (x: a). {:pattern mem x l} mem x l ==> p x}){a << a \/ a === a /\ l << l}   -> l':     list (x: a{p x})       { length l = length l' /\         (forall (i: nat{i < length l /\ i < length l'}). {:pattern index l i} index l i = index l' i         ) }
(declare-fun Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd () Term)
; kinding_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
; interpretation_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd)
     (and
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
          (HasType @x3 (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd.2))
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(580,15-592,12)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
(declare-fun FStar.List.Tot.Base.list_ref@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.list_ref@tok @x0) @x1) @x2)
     (FStar.List.Tot.Base.list_ref @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.list_ref@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.List.Tot.Base.list_ref))
  :named token_correspondence_FStar.List.Tot.Base.list_ref))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.List.Tot.Base.list_ref@tok Tm_arrow_7050e99de08a6e0f67a969681d0ef4cd))
     ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.list_ref@tok @x1) @x2) @x3)
        (FStar.List.Tot.Base.list_ref @x1 @x2 @x3))
       :pattern ((FStar.List.Tot.Base.list_ref @x1 @x2 @x3))
       :qid function_token_typing_FStar.List.Tot.Base.list_ref.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.list_ref@tok))
    :qid function_token_typing_FStar.List.Tot.Base.list_ref))
  :named function_token_typing_FStar.List.Tot.Base.list_ref))






; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
      (HasType @x2 (Tm_refine_5a8e5dc718b90b8ba1e9e16c146a4557 @x0 @x1)))
     (HasType
      (FStar.List.Tot.Base.list_ref @x0 @x1 @x2)
      (Tm_refine_bfea7641be0954a6932fc5763dc8e7d5 @x0 @x2 @x1)))
    :pattern ((FStar.List.Tot.Base.list_ref @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.list_ref))
  :named typing_FStar.List.Tot.Base.list_ref))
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
(declare-fun Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811)
     (and
      (HasTypeFuel @u0 @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
      ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(586,2-592,12)
       (ApplyTT x_01db5dfcb4276399c52cb5e59433b781_1 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
    :qid refinement_interpretation_Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
  :named refinement_interpretation_Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
; haseq for Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
   (Valid (Prims.hasEq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
  :named haseqTm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))

(declare-fun Tm_refine_7e4de43965a2f07095d02cf691b44eca (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e4de43965a2f07095d02cf691b44eca))
  :named refinement_kinding_Tm_refine_7e4de43965a2f07095d02cf691b44eca))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_82c44ef3b96280e42850e4871bbd814a_2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x2)))
    :qid refinement_interpretation_Tm_refine_7e4de43965a2f07095d02cf691b44eca))
  :named refinement_interpretation_Tm_refine_7e4de43965a2f07095d02cf691b44eca))
; haseq for Tm_refine_7e4de43965a2f07095d02cf691b44eca
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x0))))
    :qid haseqTm_refine_7e4de43965a2f07095d02cf691b44eca))
  :named haseqTm_refine_7e4de43965a2f07095d02cf691b44eca))











(declare-fun Tm_refine_d31c599199de3fbe588d556f06d6afc1 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_d31c599199de3fbe588d556f06d6afc1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d31c599199de3fbe588d556f06d6afc1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d31c599199de3fbe588d556f06d6afc1)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
      ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (=
       (FStar.List.Tot.Base.length
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_82c44ef3b96280e42850e4871bbd814a_2)
       (FStar.List.Tot.Base.length U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x1))
      ;; def=FStar.List.Tot.Base.fst(584,4-584,62); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x1))
         ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (=
          (FStar.List.Tot.Base.index
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_82c44ef3b96280e42850e4871bbd814a_2
           @x2)
          (FStar.List.Tot.Base.index U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x1 @x2)))
        :pattern
         ((FStar.List.Tot.Base.index.fuel_instrumented
           ZFuel
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_82c44ef3b96280e42850e4871bbd814a_2
           @x2))
        :qid refinement_interpretation_Tm_refine_d31c599199de3fbe588d556f06d6afc1.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d31c599199de3fbe588d556f06d6afc1))
    :qid refinement_interpretation_Tm_refine_d31c599199de3fbe588d556f06d6afc1))
  :named refinement_interpretation_Tm_refine_d31c599199de3fbe588d556f06d6afc1))
; haseq for Tm_refine_d31c599199de3fbe588d556f06d6afc1
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d31c599199de3fbe588d556f06d6afc1))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))))
  :named haseqTm_refine_d31c599199de3fbe588d556f06d6afc1))



(declare-fun Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_17cc39276606ae4ec365bc9f31bc3b11))
  :named refinement_kinding_Tm_refine_17cc39276606ae4ec365bc9f31bc3b11))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_17cc39276606ae4ec365bc9f31bc3b11))
  :named refinement_interpretation_Tm_refine_17cc39276606ae4ec365bc9f31bc3b11))
; haseq for Tm_refine_17cc39276606ae4ec365bc9f31bc3b11
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x0 @x1))))
    :qid haseqTm_refine_17cc39276606ae4ec365bc9f31bc3b11))
  :named haseqTm_refine_17cc39276606ae4ec365bc9f31bc3b11))

(declare-fun Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130))
  :named refinement_kinding_Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
      ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (=
       (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)
       (FStar.List.Tot.Base.length U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x1))
      ;; def=FStar.List.Tot.Base.fst(584,4-584,62); use=FStar.List.Tot.Base.fst(586,2-592,12)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_17cc39276606ae4ec365bc9f31bc3b11 @x2 @x1))
         ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (=
          (FStar.List.Tot.Base.index U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)
          (FStar.List.Tot.Base.index U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x1 @x3)))
        :pattern
         ((FStar.List.Tot.Base.index.fuel_instrumented
           ZFuel
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x2
           @x3))
        :qid refinement_interpretation_Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x2)))
    :qid refinement_interpretation_Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130))
  :named refinement_interpretation_Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130))
; haseq for Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,9-584,65); use=FStar.List.Tot.Base.fst(586,2-592,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x0))))
    :qid haseqTm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130))
  :named haseqTm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130))











(declare-fun Tm_refine_7b54de3c755770216dd6de24eb37b201 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(591,6-591,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b54de3c755770216dd6de24eb37b201))
  :named refinement_kinding_Tm_refine_7b54de3c755770216dd6de24eb37b201))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(591,6-591,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(591,6-591,29)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_82c44ef3b96280e42850e4871bbd814a_2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(591,6-591,29)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
         (Prims.Cons
          U_zero
          Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
          @x2
          (FStar.List.Tot.Base.list_ref
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_01db5dfcb4276399c52cb5e59433b781_1
           @x3)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7b54de3c755770216dd6de24eb37b201))
  :named refinement_interpretation_Tm_refine_7b54de3c755770216dd6de24eb37b201))
; haseq for Tm_refine_7b54de3c755770216dd6de24eb37b201
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(591,6-591,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x0 @x1))))
    :qid haseqTm_refine_7b54de3c755770216dd6de24eb37b201))
  :named haseqTm_refine_7b54de3c755770216dd6de24eb37b201))







(declare-fun Tm_refine_f24c74057a8c2dc96e183f9e13f948a7 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f24c74057a8c2dc96e183f9e13f948a7 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f24c74057a8c2dc96e183f9e13f948a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(592,10-592,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f24c74057a8c2dc96e183f9e13f948a7)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(592,10-592,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_82c44ef3b96280e42850e4871bbd814a_2)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(592,10-592,12)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         U_zero
         Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
         (Prims.Nil U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f24c74057a8c2dc96e183f9e13f948a7))
    :qid refinement_interpretation_Tm_refine_f24c74057a8c2dc96e183f9e13f948a7))
  :named refinement_interpretation_Tm_refine_f24c74057a8c2dc96e183f9e13f948a7))
; haseq for Tm_refine_f24c74057a8c2dc96e183f9e13f948a7
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f24c74057a8c2dc96e183f9e13f948a7))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_f24c74057a8c2dc96e183f9e13f948a7))








; Encoding query formula : (forall (l': Prims.list (x: a{p x})).
;     Prims.hasEq Prims.nat /\
;     (FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' ==>
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;           (i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;             i < FStar.List.Tot.Base.length l) /\
;           (forall (any_result:
;               i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.List.Tot.Base.index l i == any_result ==>
;                   i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;                   i < FStar.List.Tot.Base.length l'))))) /\
; (forall (k:
;     Prims.pure_post (l':
;         Prims.list (x: a{p x})
;           { FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' /\
;             (forall (i:
;                 Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;                 {:pattern FStar.List.Tot.Base.index l i}
;                 FStar.List.Tot.Base.index l i = FStar.List.Tot.Base.index l' i) })).
;     (forall (x:
;         l':
;         Prims.list (x: a{p x})
;           { FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' /\
;             (forall (i:
;                 Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;                 {:pattern FStar.List.Tot.Base.index l i}
;                 FStar.List.Tot.Base.index l i = FStar.List.Tot.Base.index l' i) }).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Cons? l) /\ ~(Nil? l) ==> Prims.l_False) /\
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         FStar.List.Tot.Base.mem b l /\
;         (forall (pure_result: Prims.unit).
;             FStar.List.Tot.Base.mem b l ==>
;             p b /\
;             (forall (pure_result: Prims.unit).
;                 p b ==>
;                 (forall (x: a). {:pattern FStar.List.Tot.Base.mem x b}
;                     FStar.List.Tot.Base.mem x b ==> FStar.List.Tot.Base.mem x l) /\
;                 (forall (pure_result: Prims.unit).
;                     (forall (x: a). {:pattern FStar.List.Tot.Base.mem x b}
;                         FStar.List.Tot.Base.mem x b ==> FStar.List.Tot.Base.mem x l) ==>
;                     p b /\
;                     (forall (any_result: a).
;                         b == any_result ==>
;                         (forall (x: a). {:pattern FStar.List.Tot.Base.mem x b}
;                             FStar.List.Tot.Base.mem x b ==> p x) /\ (a << a \/ b << l) /\
;                         (forall (any_result: Prims.list a).
;                             b == any_result ==>
;                             (forall (any_result:
;                                 l':
;                                 Prims.list (x: a{p x})
;                                   { FStar.List.Tot.Base.length b = FStar.List.Tot.Base.length l' /\
;                                     (forall (i:
;                                         Prims.nat
;                                           { i < FStar.List.Tot.Base.length b /\
;                                             i < FStar.List.Tot.Base.length l' }).
;                                         {:pattern FStar.List.Tot.Base.index b i}
;                                         FStar.List.Tot.Base.index b i =
;                                         FStar.List.Tot.Base.index l' i) }).
;                                 FStar.List.Tot.Base.list_ref b == any_result ==>
;                                 (forall (return_val:
;                                     l':
;                                     Prims.list (x: a{p x})
;                                       { FStar.List.Tot.Base.length b = FStar.List.Tot.Base.length l' /\
;                                         (forall (i:
;                                             Prims.nat
;                                               { i < FStar.List.Tot.Base.length b /\
;                                                 i < FStar.List.Tot.Base.length l' }).
;                                             {:pattern FStar.List.Tot.Base.index b i}
;                                             FStar.List.Tot.Base.index b i =
;                                             FStar.List.Tot.Base.index l' i) }).
;                                     return_val == FStar.List.Tot.Base.list_ref b ==>
;                                     FStar.List.Tot.Base.list_ref b == return_val ==>
;                                     (forall (any_result: Prims.list (x: a{p x})).
;                                         b :: FStar.List.Tot.Base.list_ref b == any_result ==>
;                                         FStar.List.Tot.Base.length l =
;                                         FStar.List.Tot.Base.length (b ::
;                                             FStar.List.Tot.Base.list_ref b) /\
;                                         (forall (i:
;                                             Prims.nat
;                                               { i < FStar.List.Tot.Base.length l /\
;                                                 i <
;                                                 FStar.List.Tot.Base.length (b ::
;                                                     FStar.List.Tot.Base.list_ref b) }).
;                                             {:pattern FStar.List.Tot.Base.index l i}
;                                             FStar.List.Tot.Base.index l i =
;                                             FStar.List.Tot.Base.index (b ::
;                                                 FStar.List.Tot.Base.list_ref b)
;                                               i)))))))))) /\
;     (~(Cons? l) ==>
;       l == [] ==>
;       FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length [] /\
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length []}).
;           {:pattern FStar.List.Tot.Base.index l i}
;           FStar.List.Tot.Base.index l i = FStar.List.Tot.Base.index [] i)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_ref’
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
   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
   (and
    ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Prims.list U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
       ;; def=FStar.List.Tot.Base.fst(73,27-585,16); use=FStar.List.Tot.Base.fst(586,2-592,12)
       (and
        ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
        (or
         label_1
         ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (Valid
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(586,2-592,12)
          (Prims.hasEq U_zero Prims.nat)))
        (implies
         ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (=
          (FStar.List.Tot.Base.length
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_82c44ef3b96280e42850e4871bbd814a_2)
          (FStar.List.Tot.Base.length U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x0))
         ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x0))
            ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
            (and
             (implies
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
              (and
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
               (<
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_82c44ef3b96280e42850e4871bbd814a_2)))
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
               (<
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811 @x0))))
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
               (<
                (BoxInt_proj_0 @x1)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_82c44ef3b96280e42850e4871bbd814a_2)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(586,2-592,12)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 (Tm_refine_7e4de43965a2f07095d02cf691b44eca @x0))
                 ;; def=FStar.List.Tot.Base.fst(89,34-584,13); use=FStar.List.Tot.Base.fst(586,2-592,12)
                 (= @x1 @x2))
                ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(586,2-592,12)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                    ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(586,2-592,12)
                    (=
                     (FStar.List.Tot.Base.index
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_82c44ef3b96280e42850e4871bbd814a_2
                      @x1)
                     @x3)
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
                    (<
                     (BoxInt_proj_0 @x1)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_82c44ef3b96280e42850e4871bbd814a_2)))
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
                    (<
                     (BoxInt_proj_0 @x1)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       U_zero
                       Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                       @x0))))
                   ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,60-584,61)
                   (or
                    label_3
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(586,2-592,12)
                    (<
                     (BoxInt_proj_0 @x1)
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       U_zero
                       Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                       @x0)))))
                  :qid @query.3)))
               :qid @query.2))))
           :qid @query.1)))))
      :qid @query))
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Tm_refine_d31c599199de3fbe588d556f06d6afc1))
        ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(586,2-592,12)
        (forall ((@x1 Term))
         (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
          (Valid
           ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
           (ApplyTT @x0 @x1))
          :pattern ((ApplyTT @x0 @x1))
          :qid @query.5)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
       (and
        (implies
         ;; def=FStar.List.Tot.Base.fst(585,23-585,24); use=FStar.List.Tot.Base.fst(586,8-586,9)
         (and
          ;; def=FStar.List.Tot.Base.fst(585,23-585,24); use=FStar.List.Tot.Base.fst(586,8-586,9)
          (not
           ;; def=FStar.List.Tot.Base.fst(585,23-585,24); use=FStar.List.Tot.Base.fst(586,8-586,9)
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_82c44ef3b96280e42850e4871bbd814a_2)))
          ;; def=FStar.List.Tot.Base.fst(585,23-585,24); use=FStar.List.Tot.Base.fst(586,8-586,9)
          (not
           ;; def=FStar.List.Tot.Base.fst(585,23-585,24); use=FStar.List.Tot.Base.fst(586,8-586,9)
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_82c44ef3b96280e42850e4871bbd814a_2))))
         label_4)
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(586,2-592,12)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(586,2-592,12)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(585,23-587,12); use=FStar.List.Tot.Base.fst(586,8-587,12)
               (=
                x_82c44ef3b96280e42850e4871bbd814a_2
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(588,6-588,12)
              (and
               ;; def=FStar.List.Tot.Base.fst(588,13-588,23); use=FStar.List.Tot.Base.fst(588,6-588,12)
               (or
                label_5
                ;; def=FStar.List.Tot.Base.fst(588,13-588,23); use=FStar.List.Tot.Base.fst(588,6-588,12)
                (BoxBool_proj_0
                 (FStar.List.Tot.Base.mem
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  @x1
                  x_82c44ef3b96280e42850e4871bbd814a_2)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(588,6-588,12)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.unit)
                   ;; def=FStar.List.Tot.Base.fst(588,13-588,23); use=FStar.List.Tot.Base.fst(588,6-588,12)
                   (BoxBool_proj_0
                    (FStar.List.Tot.Base.mem
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     @x1
                     x_82c44ef3b96280e42850e4871bbd814a_2)))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(589,6-589,12)
                  (and
                   ;; def=FStar.List.Tot.Base.fst(589,13-589,19); use=FStar.List.Tot.Base.fst(589,6-589,12)
                   (or
                    label_6
                    ;; def=FStar.List.Tot.Base.fst(589,13-589,19); use=FStar.List.Tot.Base.fst(589,6-589,12)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(589,13-589,19); use=FStar.List.Tot.Base.fst(589,6-589,12)
                     (ApplyTT x_01db5dfcb4276399c52cb5e59433b781_1 @x1)))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(589,6-589,12)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.unit)
                       ;; def=FStar.List.Tot.Base.fst(589,13-589,19); use=FStar.List.Tot.Base.fst(589,6-589,12)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(589,13-589,19); use=FStar.List.Tot.Base.fst(589,6-589,12)
                        (ApplyTT x_01db5dfcb4276399c52cb5e59433b781_1 @x1)))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(590,6-590,12)
                      (and
                       ;; def=FStar.List.Tot.Base.fst(590,13-590,65); use=FStar.List.Tot.Base.fst(590,6-590,12)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 x_9cd1733a5204f989dbb2f01d5984df93_0)
                           ;; def=FStar.List.Tot.Base.fst(590,44-590,52); use=FStar.List.Tot.Base.fst(590,6-590,12)
                           (BoxBool_proj_0
                            (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x5 @x2)))
                          ;; def=FStar.List.Tot.Base.fst(590,57-590,64); use=FStar.List.Tot.Base.fst(590,6-590,12)
                          (or
                           label_7
                           ;; def=FStar.List.Tot.Base.fst(590,57-590,64); use=FStar.List.Tot.Base.fst(590,6-590,12)
                           (BoxBool_proj_0
                            (FStar.List.Tot.Base.mem
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             @x5
                             x_82c44ef3b96280e42850e4871bbd814a_2))))
                         :pattern
                          ((FStar.List.Tot.Base.mem.fuel_instrumented
                            ZFuel
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            @x5
                            @x2))
                         :qid @query.10))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(590,6-590,12)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.unit)
                           ;; def=FStar.List.Tot.Base.fst(590,13-590,65); use=FStar.List.Tot.Base.fst(590,6-590,12)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                               ;; def=FStar.List.Tot.Base.fst(590,44-590,52); use=FStar.List.Tot.Base.fst(590,6-590,12)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 @x2)))
                              ;; def=FStar.List.Tot.Base.fst(590,57-590,64); use=FStar.List.Tot.Base.fst(590,6-590,12)
                              (BoxBool_proj_0
                               (FStar.List.Tot.Base.mem
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x6
                                x_82c44ef3b96280e42850e4871bbd814a_2)))
                             :pattern
                              ((FStar.List.Tot.Base.mem.fuel_instrumented
                                ZFuel
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x6
                                @x2))
                             :qid @query.12)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
                          (and
                           ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(591,6-591,8)
                           (or
                            label_8
                            ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(591,6-591,8)
                            (Valid
                             ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(591,6-591,8)
                             (ApplyTT x_01db5dfcb4276399c52cb5e59433b781_1 @x1)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(586,2-592,12)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                               ;; def=Prims.fst(578,11-578,13); use=FStar.List.Tot.Base.fst(586,2-592,12)
                               (= @x1 @x6))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(586,2-592,12)
                              (and
                               ;; def=FStar.List.Tot.Base.fst(581,2-581,46); use=FStar.List.Tot.Base.fst(591,27-591,29)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   ;; def=FStar.List.Tot.Base.fst(581,31-581,38); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     @x2)))
                                  ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                  (or
                                   label_9
                                   ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                   (Valid
                                    ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                    (ApplyTT x_01db5dfcb4276399c52cb5e59433b781_1 @x7))))
                                 :pattern
                                  ((FStar.List.Tot.Base.mem.fuel_instrumented
                                    ZFuel
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7
                                    @x2))
                                 :qid @query.14))
                               ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(591,27-591,29)
                               (or
                                label_10
                                ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                (Valid
                                 ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                 (Prims.precedes
                                  (U_succ U_zero)
                                  (U_succ U_zero)
                                  Prims.eqtype
                                  Prims.eqtype
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                                ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                (Valid
                                 ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(591,27-591,29)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  @x2
                                  x_82c44ef3b96280e42850e4871bbd814a_2)))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(586,2-592,12)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                   ;; def=FStar.List.Tot.Base.fst(580,49-587,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                   (= @x2 @x7))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x2))
                                      ;; def=FStar.List.Tot.Base.fst(582,9-591,29); use=FStar.List.Tot.Base.fst(591,12-591,29)
                                      (=
                                       (FStar.List.Tot.Base.list_ref
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_01db5dfcb4276399c52cb5e59433b781_1
                                        @x2)
                                       @x8))
                                     ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x9
                                          (Tm_refine_aabe50afb1faf8e8ddf6e43c3c6b6130 @x2))
                                         ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                         (=
                                          @x9
                                          (FStar.List.Tot.Base.list_ref
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_01db5dfcb4276399c52cb5e59433b781_1
                                           @x2))
                                         ;; def=Prims.fst(578,20-578,22); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                         (=
                                          (FStar.List.Tot.Base.list_ref
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_01db5dfcb4276399c52cb5e59433b781_1
                                           @x2)
                                          @x9))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x10
                                             (Prims.list
                                              U_zero
                                              Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))
                                            ;; def=FStar.List.Tot.Base.fst(582,9-591,29); use=FStar.List.Tot.Base.fst(586,2-592,12)
                                            (=
                                             (Prims.Cons
                                              U_zero
                                              Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                                              @x1
                                              (FStar.List.Tot.Base.list_ref
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               x_01db5dfcb4276399c52cb5e59433b781_1
                                               @x2))
                                             @x10))
                                           ;; def=FStar.List.Tot.Base.fst(583,4-584,62); use=FStar.List.Tot.Base.fst(591,6-591,29)
                                           (and
                                            ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(591,6-591,29)
                                            (or
                                             label_11
                                             ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(591,6-591,29)
                                             (=
                                              (FStar.List.Tot.Base.length
                                               U_zero
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               x_82c44ef3b96280e42850e4871bbd814a_2)
                                              (FStar.List.Tot.Base.length
                                               U_zero
                                               Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                                               (Prims.Cons
                                                U_zero
                                                Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                                                @x1
                                                (FStar.List.Tot.Base.list_ref
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 x_01db5dfcb4276399c52cb5e59433b781_1
                                                 @x2)))))
                                            ;; def=FStar.List.Tot.Base.fst(584,4-584,62); use=FStar.List.Tot.Base.fst(591,6-591,29)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (HasType
                                                @x11
                                                (Tm_refine_7b54de3c755770216dd6de24eb37b201 @x1 @x2))
                                               ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(591,6-591,29)
                                               (or
                                                label_12
                                                ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(591,6-591,29)
                                                (=
                                                 (FStar.List.Tot.Base.index
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  x_82c44ef3b96280e42850e4871bbd814a_2
                                                  @x11)
                                                 (FStar.List.Tot.Base.index
                                                  U_zero
                                                  Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                                                  (Prims.Cons
                                                   U_zero
                                                   Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                                                   @x1
                                                   (FStar.List.Tot.Base.list_ref
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_01db5dfcb4276399c52cb5e59433b781_1
                                                    @x2))
                                                  @x11))))
                                              :pattern
                                               ((FStar.List.Tot.Base.index.fuel_instrumented
                                                 ZFuel
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 x_82c44ef3b96280e42850e4871bbd814a_2
                                                 @x11))
                                              :qid @query.19))))
                                          :qid @query.18)))
                                       :qid @query.17)))
                                    :qid @query.16)))
                                 :qid @query.15))))
                             :qid @query.13))))
                         :qid @query.11))))
                     :qid @query.9))))
                 :qid @query.8))))
             :qid @query.7)))
          :qid @query.6))
        (implies
         ;; def=Prims.fst(355,18-355,39); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (and
          ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(586,2-592,12)
          (not
           ;; def=FStar.List.Tot.Base.fst(585,23-585,24); use=FStar.List.Tot.Base.fst(586,8-586,9)
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_82c44ef3b96280e42850e4871bbd814a_2)))
          ;; def=FStar.List.Tot.Base.fst(585,23-592,6); use=FStar.List.Tot.Base.fst(586,8-592,6)
          (=
           x_82c44ef3b96280e42850e4871bbd814a_2
           (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
         ;; def=FStar.List.Tot.Base.fst(583,4-584,62); use=FStar.List.Tot.Base.fst(592,10-592,12)
         (and
          ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(592,10-592,12)
          (or
           label_13
           ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(592,10-592,12)
           (=
            (FStar.List.Tot.Base.length
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_82c44ef3b96280e42850e4871bbd814a_2)
            (FStar.List.Tot.Base.length
             U_zero
             Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
             (Prims.Nil U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811))))
          ;; def=FStar.List.Tot.Base.fst(584,4-584,62); use=FStar.List.Tot.Base.fst(592,10-592,12)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 Tm_refine_f24c74057a8c2dc96e183f9e13f948a7)
             ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(592,10-592,12)
             (or
              label_14
              ;; def=FStar.List.Tot.Base.fst(584,39-584,61); use=FStar.List.Tot.Base.fst(592,10-592,12)
              (=
               (FStar.List.Tot.Base.index
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_82c44ef3b96280e42850e4871bbd814a_2
                @x1)
               (FStar.List.Tot.Base.index
                U_zero
                Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811
                (Prims.Nil U_zero Tm_refine_db47dcf87a2f9d7abbf9d4a2b35b3811)
                @x1))))
            :pattern
             ((FStar.List.Tot.Base.index.fuel_instrumented
               ZFuel
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_82c44ef3b96280e42850e4871bbd814a_2
               @x1))
            :qid @query.20))))))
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

; QUERY ID: (FStar.List.Tot.Base.list_ref, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: 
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
(declare-fun Tm_refine_1678b5432c1100c8d0cc6a216230fe5a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
  :named refinement_kinding_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(581,2-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x2)
          ;; def=FStar.List.Tot.Base.fst(581,31-581,38); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x1)))
         ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (ApplyTT @x3 @x4)))
        :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x2 @x4 @x1))
        :qid refinement_interpretation_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
  :named refinement_interpretation_Tm_refine_1678b5432c1100c8d0cc6a216230fe5a))
; haseq for Tm_refine_1678b5432c1100c8d0cc6a216230fe5a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,49-582,1); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1))))
    :qid haseqTm_refine_1678b5432c1100c8d0cc6a216230fe5a))
  :named haseqTm_refine_1678b5432c1100c8d0cc6a216230fe5a))

(declare-fun Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd))
  :named refinement_kinding_Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(581,2-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x2)
          ;; def=FStar.List.Tot.Base.fst(581,31-581,38); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x6 @x1)))
         ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(581,43-581,46); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (ApplyTT @x3 @x6)))
        :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x2 @x6 @x1))
        :qid refinement_interpretation_Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd.1))
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
      (or
       ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
        (Prims.precedes (U_succ U_zero) (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x4))
       ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
       (and
        ;; def=FStar.List.Tot.Base.fst(580,15-585,19); use=FStar.List.Tot.Base.fst(585,0-592,12)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(580,15-585,19); use=FStar.List.Tot.Base.fst(585,0-592,12)
         (Prims.op_Equals_Equals_Equals (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x4))
        ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(586,2-592,12); use=FStar.List.Tot.Base.fst(586,2-592,12)
         (Prims.precedes U_zero U_zero (Prims.list U_zero @x2) (Prims.list U_zero @x4) @x1 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd))
  :named refinement_interpretation_Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd))
; haseq for Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd))
  :named haseqTm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd))
(declare-fun Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(582,24-582,27); use=FStar.List.Tot.Base.fst(585,8-585,16)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; haseq for Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(582,18-582,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1))))
    :qid haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))

(declare-fun Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named refinement_kinding_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x2) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named refinement_interpretation_Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
; haseq for Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3c1b29c09ebbdfc90a7954aefc735f26))
  :named haseqTm_refine_3c1b29c09ebbdfc90a7954aefc735f26))






; Encoding query formula : forall (a: Prims.eqtype)
;   (p: (_: a -> Prims.prop))
;   (l:
;   Prims.list a
;     {forall (x: a). {:pattern FStar.List.Tot.Base.mem x l} FStar.List.Tot.Base.mem x l ==> p x})
;   (a: Prims.eqtype)
;   (p: (_: a -> Prims.prop))
;   (l:
;   (l:
;     Prims.list a
;       {forall (x: a). {:pattern FStar.List.Tot.Base.mem x l} FStar.List.Tot.Base.mem x l ==> p x})
;     {a << a \/ a === a /\ l << l}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l': Prims.list (x: a{p x})).
;     Prims.hasEq Prims.nat /\
;     (FStar.List.Tot.Base.length l = FStar.List.Tot.Base.length l' ==>
;       (forall (i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;           (i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;             i < FStar.List.Tot.Base.length l) /\
;           (forall (any_result:
;               i: Prims.nat{i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l'}).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.List.Tot.Base.index l i == any_result ==>
;                   i < FStar.List.Tot.Base.length l /\ i < FStar.List.Tot.Base.length l' ==>
;                   i < FStar.List.Tot.Base.length l'))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_ref’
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
   ;; def=FStar.List.Tot.Base.fst(585,0-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
       (HasType @x2 (Tm_refine_1678b5432c1100c8d0cc6a216230fe5a @x0 @x1))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x3))
       (HasType @x5 (Tm_refine_1a0e6ebf7c78312ba50a9f8d4522a6fd @x3 @x4 @x0 @x2)))
      ;; def=FStar.List.Tot.Base.fst(580,15-592,12); use=FStar.List.Tot.Base.fst(585,0-592,12)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Prims.list U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x3)))
         ;; def=FStar.List.Tot.Base.fst(73,27-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.List.Tot.Base.fst(585,8-585,16)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.List.Tot.Base.fst(583,4-583,24); use=FStar.List.Tot.Base.fst(585,8-585,16)
           (=
            (FStar.List.Tot.Base.length U_zero @x3 @x5)
            (FStar.List.Tot.Base.length
             U_zero
             (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x3)
             @x6))
           ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x3 @x5 @x4 @x6))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(585,8-585,16)
              (and
               (implies
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                (and
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                 (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x3 @x5)))
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                 (<
                  (BoxInt_proj_0 @x7)
                  (BoxInt_proj_0
                   (FStar.List.Tot.Base.length
                    U_zero
                    (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x3)
                    @x6))))
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,47-584,48)
                (or
                 label_2
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                 (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x3 @x5)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(585,8-585,16)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (Tm_refine_3c1b29c09ebbdfc90a7954aefc735f26 @x3 @x5 @x4 @x6))
                   ;; def=FStar.List.Tot.Base.fst(89,34-584,13); use=FStar.List.Tot.Base.fst(585,8-585,16)
                   (= @x7 @x8))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(585,8-585,16)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 @x3)
                      ;; def=FStar.List.Tot.Base.fst(585,8-585,16); use=FStar.List.Tot.Base.fst(585,8-585,16)
                      (= (FStar.List.Tot.Base.index U_zero @x3 @x5 @x7) @x9)
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x3 @x5)))
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x3)
                         @x6))))
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(584,60-584,61)
                     (or
                      label_3
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(585,8-585,16)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0
                        (FStar.List.Tot.Base.length
                         U_zero
                         (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x4 @x3)
                         @x6)))))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2)))))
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

; QUERY ID: (FStar.List.Tot.Base.list_ref, 3)
; STATUS: unsat
