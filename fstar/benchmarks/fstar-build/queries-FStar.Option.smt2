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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___12 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) (_: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.bool).
;     (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(None? _) /\ ~(Some? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let isNone’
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
       (HasType @x0 (Tm_type uu___12))
       (HasType @x1 (FStar.Pervasives.Native.option uu___12 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Option.fst(23,13-25,19)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(23,13-25,19)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(23,13-25,19)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2))
          ;; def=FStar.Option.fst(23,13-25,19); use=FStar.Option.fst(23,13-25,19)
          (not
           ;; def=FStar.Option.fst(23,13-25,19); use=FStar.Option.fst(23,13-25,19)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___12 @x0 @x1)))
          ;; def=FStar.Option.fst(23,13-25,19); use=FStar.Option.fst(23,13-25,19)
          (not
           ;; def=FStar.Option.fst(23,13-25,19); use=FStar.Option.fst(23,13-25,19)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___12 @x0 @x1))))
         label_1)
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

; QUERY ID: (FStar.Option.isNone, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___12 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) (_: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.bool).
;     (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Some? _) /\ ~(None? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let isSome’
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
       (HasType @x0 (Tm_type uu___12))
       (HasType @x1 (FStar.Pervasives.Native.option uu___12 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Option.fst(30,13-32,17)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(30,13-32,17)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(30,13-32,17)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2))
          ;; def=FStar.Option.fst(30,13-32,17); use=FStar.Option.fst(30,13-32,17)
          (not
           ;; def=FStar.Option.fst(30,13-32,17); use=FStar.Option.fst(30,13-32,17)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___12 @x0 @x1)))
          ;; def=FStar.Option.fst(30,13-32,17); use=FStar.Option.fst(30,13-32,17)
          (not
           ;; def=FStar.Option.fst(30,13-32,17); use=FStar.Option.fst(30,13-32,17)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___12 @x0 @x1))))
         label_1)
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

; QUERY ID: (FStar.Option.isSome, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.exn () Term)
(declare-fun Prims.string () Term)
; _: result a {pre} -> Prims.prop
(declare-fun Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (= 329 (Term_constr_id Prims.exn)) :named constructor_distinct_Prims.exn))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe))
   (! (= 269 (Term_constr_id (FStar.Pervasives.result@tok @u0)))
    :pattern ((FStar.Pervasives.result@tok @u0))
    :qid fresh_token_FStar.Pervasives.result@tok))
  :named fresh_token_FStar.Pervasives.result@tok))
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
; function token typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named function_token_typing_Prims.exn))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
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
; kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,62); use=FStar.Pervasives.fsti(382,37-382,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
  :named kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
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
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named typing_Prims.exn))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
(push) ;; push{1
; universe local constant
(declare-fun uu___27 () Universe)
; universe local constant
(declare-fun uu___28 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(37,8-37,9); use=FStar.Option.fst(37,8-37,9)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Option.fst(37,8-37,9); use=FStar.Option.fst(37,8-37,9)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de))
  :named non_total_function_typing_Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.All.ML 'b)) (_: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;     (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;         {:pattern Prims.guard_free (k rb)}
;         k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;         (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;             {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Some? _) /\ ~(None? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map’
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
       (HasType @x0 (Tm_type uu___27))
       (HasType @x1 (Tm_type uu___28))
       (HasType @x2 (Non_total_Tm_arrow_3344f29fe23fc58672b0e41905c4c5de @x0 @x1))
       (HasType @x3 (FStar.Pervasives.Native.option uu___27 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (FStar.Pervasives.ex_post uu___28 (FStar.Pervasives.Native.option uu___28 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.Option.fst(37,12-39,16)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.Option.fst(37,12-39,16)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.Option.fst(37,12-39,16)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (FStar.Pervasives.ex_post uu___28 (FStar.Pervasives.Native.option uu___28 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.Option.fst(37,12-39,16)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.Option.fst(37,12-39,16)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.Option.fst(37,12-39,16)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Option.fst(37,12-39,16); use=FStar.Option.fst(37,12-39,16)
             (not
              ;; def=FStar.Option.fst(37,12-39,16); use=FStar.Option.fst(37,12-39,16)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___27 @x0 @x3)))
             ;; def=FStar.Option.fst(37,12-39,16); use=FStar.Option.fst(37,12-39,16)
             (not
              ;; def=FStar.Option.fst(37,12-39,16); use=FStar.Option.fst(37,12-39,16)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___27 @x0 @x3))))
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

; QUERY ID: (FStar.Option.map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
; universe local constant
(declare-fun uu___23 () Universe)
(declare-fun label_1 () Bool)
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(44,11-44,12); use=FStar.Option.fst(44,11-44,12)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(44,11-44,12); use=FStar.Option.fst(44,11-44,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u4 @u5)))
    :qid FStar.Option_pre_typing_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.Option_pre_typing_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(44,11-44,12); use=FStar.Option.fst(44,11-44,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Option.fst(44,11-44,12); use=FStar.Option.fst(44,11-44,12)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Option_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.Option_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.Option_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> 'b)) (_: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;     (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Some? _) /\ ~(None? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mapTot’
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
       (HasType @x0 (Tm_type uu___22))
       (HasType @x1 (Tm_type uu___23))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___22 uu___23))
       (HasType @x3 (FStar.Pervasives.Native.option uu___22 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post uu___23 (FStar.Pervasives.Native.option uu___23 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Option.fst(44,15-46,16)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(44,15-46,16)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(44,15-46,16)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2))
          ;; def=FStar.Option.fst(44,15-46,16); use=FStar.Option.fst(44,15-46,16)
          (not
           ;; def=FStar.Option.fst(44,15-46,16); use=FStar.Option.fst(44,15-46,16)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___22 @x0 @x3)))
          ;; def=FStar.Option.fst(44,15-46,16); use=FStar.Option.fst(44,15-46,16)
          (not
           ;; def=FStar.Option.fst(44,15-46,16); use=FStar.Option.fst(44,15-46,16)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___22 @x0 @x3))))
         label_1)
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

; QUERY ID: (FStar.Option.mapTot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___12 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) (_: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post 'a).
;     (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post 'a).
;         (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Some? _) /\ ~(None? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get’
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
       (HasType @x0 (Tm_type uu___12))
       (HasType @x1 (FStar.Pervasives.Native.option uu___12 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.Pervasives.ex_post uu___12 @x0))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.Option.fst(50,10-52,35)
          (forall ((@x3 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.Option.fst(50,10-52,35)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.Option.fst(50,10-52,35)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.Pervasives.ex_post uu___12 @x0))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.Option.fst(50,10-52,35)
             (forall ((@x4 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.Option.fst(50,10-52,35)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.Option.fst(50,10-52,35)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4))
             ;; def=FStar.Option.fst(50,10-52,35); use=FStar.Option.fst(50,10-52,35)
             (not
              ;; def=FStar.Option.fst(50,10-52,35); use=FStar.Option.fst(50,10-52,35)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___12 @x0 @x1)))
             ;; def=FStar.Option.fst(50,10-52,35); use=FStar.Option.fst(50,10-52,35)
             (not
              ;; def=FStar.Option.fst(50,10-52,35); use=FStar.Option.fst(50,10-52,35)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___12 @x0 @x1))))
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

; QUERY ID: (FStar.Option.get, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___65 () Universe)
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_1 () Bool)
; _: 'a -> option 'b
(declare-fun Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d (Term Universe Term Universe) Term)
; kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(54,22-54,45); use=FStar.Option.fst(54,30-54,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named kinding_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(54,22-54,45); use=FStar.Option.fst(54,30-54,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u3 @x4 @u5)))
    :qid FStar.Option_pre_typing_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named FStar.Option_pre_typing_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
; interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Option.fst(54,22-54,45); use=FStar.Option.fst(54,30-54,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Option.fst(54,22-54,45); use=FStar.Option.fst(54,30-54,45)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.Native.option @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Option_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x1 @u2 @x3 @u4)))
    :qid FStar.Option_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
  :named FStar.Option_interpretation_Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d))
; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (x: FStar.Pervasives.Native.option 'a)
;   (f: (_: 'a -> FStar.Pervasives.Native.option 'b)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;     (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Some? x) /\ ~(None? x) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_let_Question’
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
       (HasType @x0 (Tm_type uu___65))
       (HasType @x1 (Tm_type uu___66))
       (HasType @x2 (FStar.Pervasives.Native.option uu___65 @x0))
       (HasType @x3 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 uu___66 @x1 uu___65)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post uu___66 (FStar.Pervasives.Native.option uu___66 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Option.fst(55,4-57,18)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(55,4-57,18)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Option.fst(55,4-57,18)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2))
          ;; def=FStar.Option.fst(54,12-54,13); use=FStar.Option.fst(55,10-55,11)
          (not
           ;; def=FStar.Option.fst(54,12-54,13); use=FStar.Option.fst(55,10-55,11)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___65 @x0 @x2)))
          ;; def=FStar.Option.fst(54,12-54,13); use=FStar.Option.fst(55,10-55,11)
          (not
           ;; def=FStar.Option.fst(54,12-54,13); use=FStar.Option.fst(55,10-55,11)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___65 @x0 @x2))))
         label_1)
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

; QUERY ID: (FStar.Option.op_let_Question, 1)
; STATUS: unsat
