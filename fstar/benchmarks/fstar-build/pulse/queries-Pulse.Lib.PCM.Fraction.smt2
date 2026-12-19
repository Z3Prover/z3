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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Real.one (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.fractional (Universe Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; Equation for FStar.Real.one
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
     (FStar.Real.one @u0)
     (BoxReal 1.0))
    :pattern
     (;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
      (FStar.Real.one @u0))
    :qid equation_FStar.Real.one))
  :named equation_FStar.Real.one))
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
; Equation for Pulse.Lib.PCM.Fraction.fractional
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
     (FStar.Pervasives.Native.option
      @u0
      (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.fractional))
  :named equation_Pulse.Lib.PCM.Fraction.fractional))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Real.op_Less_Equals_Dot @x0 @x1))
     (<= (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Less_Equals_Dot))
  :named primitive_FStar.Real.op_Less_Equals_Dot))
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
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
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! ;; def=PulseCore.FractionalPermission.fst(34,20-34,40); use=PulseCore.FractionalPermission.fst(34,20-34,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (Valid
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Real.one @u0) FStar.Real.real)
    :pattern ((FStar.Real.one @u0))
    :qid typing_FStar.Real.one))
  :named typing_FStar.Real.one))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Less_Equals_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Less_Equals_Dot))
  :named typing_FStar.Real.op_Less_Equals_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Plus_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Plus_Dot))
  :named typing_FStar.Real.op_Plus_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.PCM.Fraction.fractional @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.fractional))
  :named typing_Pulse.Lib.PCM.Fraction.fractional))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
; universe local constant
(declare-fun uu___268 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   (forall (f0: Pulse.Lib.PCM.Fraction.fractional a) (f1: Pulse.Lib.PCM.Fraction.fractional a).
;       (* - Could not prove post-condition *)
;       forall (k: Prims.pure_post Prims.prop).
;         (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;         ~(None? (f0, f1)._1) /\ ~(None? (f0, f1)._2) /\ ~(Some? (f0, f1)._1 && Some? (f0, f1)._2) ==>
;         Prims.l_False) /\
;   (forall (x: Pulse.Lib.PCM.Fraction.fractional a) (y: Pulse.Lib.PCM.Fraction.fractional a).
;       (match x, y with
;         | FStar.Pervasives.Native.None , _ -> Prims.l_True
;         | _, FStar.Pervasives.Native.None  -> Prims.l_True
;         | FStar.Pervasives.Native.Some (x0, p0), FStar.Pervasives.Native.Some (x1, p1) ->
;           x0 == x1 /\ p0 +. p1 <=. FStar.Real.one) <==>
;       (match y, x with
;         | FStar.Pervasives.Native.None , _ -> Prims.l_True
;         | _, FStar.Pervasives.Native.None  -> Prims.l_True
;         | FStar.Pervasives.Native.Some (x0, p0), FStar.Pervasives.Native.Some (x1, p1) ->
;           x0 == x1 /\ p0 +. p1 <=. FStar.Real.one))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let composable’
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
      (HasType @x0 (Tm_type uu___268))
      ;; def=FStar.PCM.fst(24,48-24,78); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
      (and
       ;; def=Pulse.Lib.PCM.Fraction.fst(26,2-30,64); use=Pulse.Lib.PCM.Fraction.fst(26,2-30,64)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 (Pulse.Lib.PCM.Fraction.fractional uu___268 @x0))
           (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional uu___268 @x0)))
          ;; def=Pulse.Lib.PCM.Fraction.fst(26,2-30,64); use=Pulse.Lib.PCM.Fraction.fst(26,2-30,64)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Prims.pure_post U_zero Prims.prop))
              ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
              (forall ((@x4 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
                 (ApplyTT @x3 @x4))
                :pattern ((ApplyTT @x3 @x4))
                :qid @query.3))
              ;; def=Pulse.Lib.PCM.Fraction.fst(28,6-28,13); use=Pulse.Lib.PCM.Fraction.fst(28,6-28,13)
              (not
               ;; def=Pulse.Lib.PCM.Fraction.fst(28,6-28,13); use=Pulse.Lib.PCM.Fraction.fst(28,6-28,13)
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___268
                 (FStar.Pervasives.Native.tuple2
                  uu___268
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___268
                  uu___268
                  (FStar.Pervasives.Native.option
                   uu___268
                   (FStar.Pervasives.Native.tuple2
                    uu___268
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  (FStar.Pervasives.Native.option
                   uu___268
                   (FStar.Pervasives.Native.tuple2
                    uu___268
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___268
                   uu___268
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   @x1
                   @x2)))))
              ;; def=Pulse.Lib.PCM.Fraction.fst(29,6-29,13); use=Pulse.Lib.PCM.Fraction.fst(29,6-29,13)
              (not
               ;; def=Pulse.Lib.PCM.Fraction.fst(29,6-29,13); use=Pulse.Lib.PCM.Fraction.fst(29,6-29,13)
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___268
                 (FStar.Pervasives.Native.tuple2
                  uu___268
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___268
                  uu___268
                  (FStar.Pervasives.Native.option
                   uu___268
                   (FStar.Pervasives.Native.tuple2
                    uu___268
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  (FStar.Pervasives.Native.option
                   uu___268
                   (FStar.Pervasives.Native.tuple2
                    uu___268
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___268
                   uu___268
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   @x1
                   @x2)))))
              ;; def=Pulse.Lib.PCM.Fraction.fst(30,6-30,34); use=Pulse.Lib.PCM.Fraction.fst(30,6-30,34)
              (not
               ;; def=Pulse.Lib.PCM.Fraction.fst(30,6-30,34); use=Pulse.Lib.PCM.Fraction.fst(30,6-30,34)
               (and
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some
                  uu___268
                  (FStar.Pervasives.Native.tuple2
                   uu___268
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   uu___268
                   uu___268
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   (FStar.Pervasives.Native.Mktuple2
                    uu___268
                    uu___268
                    (FStar.Pervasives.Native.option
                     uu___268
                     (FStar.Pervasives.Native.tuple2
                      uu___268
                      U_zero
                      @x0
                      PulseCore.FractionalPermission.perm))
                    (FStar.Pervasives.Native.option
                     uu___268
                     (FStar.Pervasives.Native.tuple2
                      uu___268
                      U_zero
                      @x0
                      PulseCore.FractionalPermission.perm))
                    @x1
                    @x2))))
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some
                  uu___268
                  (FStar.Pervasives.Native.tuple2
                   uu___268
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                   uu___268
                   uu___268
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   (FStar.Pervasives.Native.option
                    uu___268
                    (FStar.Pervasives.Native.tuple2
                     uu___268
                     U_zero
                     @x0
                     PulseCore.FractionalPermission.perm))
                   (FStar.Pervasives.Native.Mktuple2
                    uu___268
                    uu___268
                    (FStar.Pervasives.Native.option
                     uu___268
                     (FStar.Pervasives.Native.tuple2
                      uu___268
                      U_zero
                      @x0
                      PulseCore.FractionalPermission.perm))
                    (FStar.Pervasives.Native.option
                     uu___268
                     (FStar.Pervasives.Native.tuple2
                      uu___268
                      U_zero
                      @x0
                      PulseCore.FractionalPermission.perm))
                    @x1
                    @x2)))))))
             label_1)
            :qid @query.2)))
         :qid @query.1))
       ;; def=FStar.PCM.fst(24,48-24,78); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 (Pulse.Lib.PCM.Fraction.fractional uu___268 @x0))
           (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional uu___268 @x0)))
          ;; def=FStar.PCM.fst(24,61-24,77); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
          (or
           label_2
           ;; def=FStar.PCM.fst(24,61-24,77); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
           (iff
            (let
              ((@lb3
                (FStar.Pervasives.Native.Mktuple2
                 uu___268
                 uu___268
                 (FStar.Pervasives.Native.option
                  uu___268
                  (FStar.Pervasives.Native.tuple2
                   uu___268
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___268
                  (FStar.Pervasives.Native.tuple2
                   uu___268
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x1
                 @x2)))
             (implies
              (and
               (not (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
               (not (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
              (ite
               (and
                (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
               ;; def=Pulse.Lib.PCM.Fraction.fst(30,38-30,64); use=Pulse.Lib.PCM.Fraction.fst(30,38-30,64)
               (and
                ;; def=Pulse.Lib.PCM.Fraction.fst(30,38-30,44); use=Pulse.Lib.PCM.Fraction.fst(30,38-30,44)
                (=
                 (FStar.Pervasives.Native.Mktuple2_@_1
                  (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
                 (FStar.Pervasives.Native.Mktuple2_@_1
                  (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
                ;; def=Pulse.Lib.PCM.Fraction.fst(30,48-30,64); use=Pulse.Lib.PCM.Fraction.fst(30,48-30,64)
                (Valid
                 ;; def=Pulse.Lib.PCM.Fraction.fst(30,48-30,64); use=Pulse.Lib.PCM.Fraction.fst(30,48-30,64)
                 (FStar.Real.op_Less_Equals_Dot
                  (FStar.Real.op_Plus_Dot
                   (FStar.Pervasives.Native.Mktuple2_@_2
                    (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
                   (FStar.Pervasives.Native.Mktuple2_@_2
                    (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
                  (FStar.Real.one Dummy_value))))
               Unreachable)))
            (let
              ((@lb3
                (FStar.Pervasives.Native.Mktuple2
                 uu___268
                 uu___268
                 (FStar.Pervasives.Native.option
                  uu___268
                  (FStar.Pervasives.Native.tuple2
                   uu___268
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___268
                  (FStar.Pervasives.Native.tuple2
                   uu___268
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x2
                 @x1)))
             (implies
              (and
               (not (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
               (not (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
              (ite
               (and
                (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
               ;; def=Pulse.Lib.PCM.Fraction.fst(30,38-30,64); use=Pulse.Lib.PCM.Fraction.fst(30,38-30,64)
               (and
                ;; def=Pulse.Lib.PCM.Fraction.fst(30,38-30,44); use=Pulse.Lib.PCM.Fraction.fst(30,38-30,44)
                (=
                 (FStar.Pervasives.Native.Mktuple2_@_1
                  (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
                 (FStar.Pervasives.Native.Mktuple2_@_1
                  (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
                ;; def=Pulse.Lib.PCM.Fraction.fst(30,48-30,64); use=Pulse.Lib.PCM.Fraction.fst(30,48-30,64)
                (Valid
                 ;; def=Pulse.Lib.PCM.Fraction.fst(30,48-30,64); use=Pulse.Lib.PCM.Fraction.fst(30,48-30,64)
                 (FStar.Real.op_Less_Equals_Dot
                  (FStar.Real.op_Plus_Dot
                   (FStar.Pervasives.Native.Mktuple2_@_2
                    (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
                   (FStar.Pervasives.Native.Mktuple2_@_2
                    (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
                  (FStar.Real.one Dummy_value))))
               Unreachable))))))
         :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.PCM.Fraction.composable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.PCM.Fraction.composable (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.composable@tok (Universe) Term)
(declare-fun Tm_abs_c0f00936dc2bba6ae112272ee018b263 (Universe Term) Term)
; symrel (fractional a)
(declare-fun Tm_arrow_31405862dd3da9cd5a37802606b83bf1 (Universe) Term)
; f0: fractional a -> f1: fractional a -> prop
(declare-fun Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 (Universe Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u1))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType
          (ApplyTT @x0 @x2)
          (FStar.PCM.symrel @u1 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u1)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
; interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u1 @x2)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for Pulse.Lib.PCM.Fraction.composable
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.composable))
  :named equation_Pulse.Lib.PCM.Fraction.composable))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Fraction.composable@tok @u0)
     (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0))
    :pattern ((Pulse.Lib.PCM.Fraction.composable@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Fraction.composable))
  :named function_token_typing_Pulse.Lib.PCM.Fraction.composable))
; haseq for Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))))
    :qid haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(27,4-30,64); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u2 @x3) @x0) @x1)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.option
           @u2
           (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))
          (FStar.Pervasives.Native.option
           @u2
           (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))
          @x0
          @x1)))
      (ite
       (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
       Prims.l_True
       (ite
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
        Prims.l_True
        (ite
         (and
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (Prims.l_and
          (Prims.eq2
           @u2
           @x3
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
          (FStar.Real.op_Less_Equals_Dot
           (FStar.Real.op_Plus_Dot
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
           (FStar.Real.one Dummy_value)))
         Tm_unit)))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
  :named interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
; kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
  :named kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
; kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
  :named kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.PCM.fst(24,48-24,78)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.PCM.fst(24,61-24,77)
         (iff
          ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
          (Valid
           ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
          (Valid
           ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
           (ApplyTT (ApplyTT @x1 @x5) @x4))))
        :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1)
       (Pulse.Lib.PCM.Fraction.composable @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
      :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
      :qid token_correspondence_Pulse.Lib.PCM.Fraction.composable.1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Fraction.composable))
  :named token_correspondence_Pulse.Lib.PCM.Fraction.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
      (FStar.PCM.symrel @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.composable))
  :named typing_Pulse.Lib.PCM.Fraction.composable))
; typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(27,4-30,64); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1)
     (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1))
    :pattern ((Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1))
    :qid typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
  :named typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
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
(declare-fun uu___269 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid @kick_partial_app_cac8c9456c3f6c34524c3397a4e91bf8))
  :named @kick_partial_app_cac8c9456c3f6c34524c3397a4e91bf8))
(declare-fun Tm_refine_a423178f66df7d3425e096326839d148 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
      (Valid
       ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
; haseq for Tm_refine_a423178f66df7d3425e096326839d148
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2))))
    :qid haseqTm_refine_a423178f66df7d3425e096326839d148))
  :named haseqTm_refine_a423178f66df7d3425e096326839d148))
; Encoding query formula : forall (a: Type)
;   (f0: Pulse.Lib.PCM.Fraction.fractional a)
;   (f1: Pulse.Lib.PCM.Fraction.fractional a {Pulse.Lib.PCM.Fraction.composable f0 f1}).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (Pulse.Lib.PCM.Fraction.fractional a)).
;     (forall (x: Pulse.Lib.PCM.Fraction.fractional a). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(None? (f0, f1)._1) /\ ~(None? (f0, f1)._2) /\ ~(Some? (f0, f1)._1 && Some? (f0, f1)._2) ==>
;       Prims.l_False) /\
;     (~(None? (f0, f1)._1) ==>
;       ~(None? (f0, f1)._2) ==>
;       (forall (b: a)
;           (b: PulseCore.FractionalPermission.perm)
;           (b: a)
;           (b: PulseCore.FractionalPermission.perm).
;           (f0, f1) == (FStar.Pervasives.Native.Some (b, b), FStar.Pervasives.Native.Some (b, b)) ==>
;           b +. b >. 0.0R))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let compose’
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
       (HasType @x0 (Tm_type uu___269))
       (HasType @x1 (Pulse.Lib.PCM.Fraction.fractional uu___269 @x0))
       (HasType @x2 (Tm_refine_a423178f66df7d3425e096326839d148 uu___269 @x0 @x1)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post uu___269 (Pulse.Lib.PCM.Fraction.fractional uu___269 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
          (forall ((@x4 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
         (and
          (implies
           ;; def=Pulse.Lib.PCM.Fraction.fst(33,4-35,31); use=Pulse.Lib.PCM.Fraction.fst(33,4-35,31)
           (and
            ;; def=Pulse.Lib.PCM.Fraction.fst(33,4-33,11); use=Pulse.Lib.PCM.Fraction.fst(33,4-33,11)
            (not
             ;; def=Pulse.Lib.PCM.Fraction.fst(33,4-33,11); use=Pulse.Lib.PCM.Fraction.fst(33,4-33,11)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None
               uu___269
               (FStar.Pervasives.Native.tuple2
                uu___269
                U_zero
                @x0
                PulseCore.FractionalPermission.perm)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___269
                uu___269
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.Mktuple2
                 uu___269
                 uu___269
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x1
                 @x2)))))
            ;; def=Pulse.Lib.PCM.Fraction.fst(34,4-34,11); use=Pulse.Lib.PCM.Fraction.fst(34,4-34,11)
            (not
             ;; def=Pulse.Lib.PCM.Fraction.fst(34,4-34,11); use=Pulse.Lib.PCM.Fraction.fst(34,4-34,11)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None
               uu___269
               (FStar.Pervasives.Native.tuple2
                uu___269
                U_zero
                @x0
                PulseCore.FractionalPermission.perm)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___269
                uu___269
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.Mktuple2
                 uu___269
                 uu___269
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x1
                 @x2)))))
            ;; def=Pulse.Lib.PCM.Fraction.fst(35,4-35,31); use=Pulse.Lib.PCM.Fraction.fst(35,4-35,31)
            (not
             ;; def=Pulse.Lib.PCM.Fraction.fst(35,4-35,31); use=Pulse.Lib.PCM.Fraction.fst(35,4-35,31)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                uu___269
                (FStar.Pervasives.Native.tuple2
                 uu___269
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm)
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 uu___269
                 uu___269
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.Mktuple2
                  uu___269
                  uu___269
                  (FStar.Pervasives.Native.option
                   uu___269
                   (FStar.Pervasives.Native.tuple2
                    uu___269
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  (FStar.Pervasives.Native.option
                   uu___269
                   (FStar.Pervasives.Native.tuple2
                    uu___269
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  @x1
                  @x2))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                uu___269
                (FStar.Pervasives.Native.tuple2
                 uu___269
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm)
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___269
                 uu___269
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.Mktuple2
                  uu___269
                  uu___269
                  (FStar.Pervasives.Native.option
                   uu___269
                   (FStar.Pervasives.Native.tuple2
                    uu___269
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  (FStar.Pervasives.Native.option
                   uu___269
                   (FStar.Pervasives.Native.tuple2
                    uu___269
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  @x1
                  @x2)))))))
           label_1)
          (implies
           ;; def=Prims.fst(355,18-355,39); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
           (and
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
            (not
             ;; def=Pulse.Lib.PCM.Fraction.fst(33,4-33,11); use=Pulse.Lib.PCM.Fraction.fst(33,4-33,11)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None
               uu___269
               (FStar.Pervasives.Native.tuple2
                uu___269
                U_zero
                @x0
                PulseCore.FractionalPermission.perm)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___269
                uu___269
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.Mktuple2
                 uu___269
                 uu___269
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x1
                 @x2)))))
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
            (not
             ;; def=Pulse.Lib.PCM.Fraction.fst(34,4-34,11); use=Pulse.Lib.PCM.Fraction.fst(34,4-34,11)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None
               uu___269
               (FStar.Pervasives.Native.tuple2
                uu___269
                U_zero
                @x0
                PulseCore.FractionalPermission.perm)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___269
                uu___269
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.option
                 uu___269
                 (FStar.Pervasives.Native.tuple2
                  uu___269
                  U_zero
                  @x0
                  PulseCore.FractionalPermission.perm))
                (FStar.Pervasives.Native.Mktuple2
                 uu___269
                 uu___269
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 (FStar.Pervasives.Native.option
                  uu___269
                  (FStar.Pervasives.Native.tuple2
                   uu___269
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x1
                 @x2))))))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 PulseCore.FractionalPermission.perm)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Fraction.fst(32,2-35,54)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 PulseCore.FractionalPermission.perm)
                        ;; def=Pulse.Lib.PCM.Fraction.fst(32,8-35,31); use=Pulse.Lib.PCM.Fraction.fst(32,8-35,31)
                        (=
                         (FStar.Pervasives.Native.Mktuple2
                          uu___269
                          uu___269
                          (FStar.Pervasives.Native.option
                           uu___269
                           (FStar.Pervasives.Native.tuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm))
                          (FStar.Pervasives.Native.option
                           uu___269
                           (FStar.Pervasives.Native.tuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm))
                          @x1
                          @x2)
                         (FStar.Pervasives.Native.Mktuple2
                          uu___269
                          uu___269
                          (FStar.Pervasives.Native.option
                           uu___269
                           (FStar.Pervasives.Native.tuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm))
                          (FStar.Pervasives.Native.option
                           uu___269
                           (FStar.Pervasives.Native.tuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm))
                          (FStar.Pervasives.Native.Some
                           uu___269
                           (FStar.Pervasives.Native.tuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm)
                           (FStar.Pervasives.Native.Mktuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm
                            @x4
                            @x5))
                          (FStar.Pervasives.Native.Some
                           uu___269
                           (FStar.Pervasives.Native.tuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm)
                           (FStar.Pervasives.Native.Mktuple2
                            uu___269
                            U_zero
                            @x0
                            PulseCore.FractionalPermission.perm
                            @x6
                            @x7)))))
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.PCM.Fraction.fst(35,45-35,53)
                       (or
                        label_2
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.PCM.Fraction.fst(35,45-35,53)
                        (Valid
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.PCM.Fraction.fst(35,45-35,53)
                         (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x5 @x7) (BoxReal 0.0)))))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.PCM.Fraction.compose, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm__@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@composable (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@one (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@op (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.Fraction.compose (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.compose@tok (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; f0: fractional a -> f1: fractional a {composable f0 f1} -> fractional a
(declare-fun Tm_arrow_68eb49983b98293f29fd2345005573ce (Universe) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_a423178f66df7d3425e096326839d148 (Universe Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
  :named @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_436db091fc4b2d56197d3841696181df))
  :named @kick_partial_app_436db091fc4b2d56197d3841696181df))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
  :named @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid @kick_partial_app_6e5a8456cf92a2f1ea2fb72e1c6c8701))
  :named @kick_partial_app_6e5a8456cf92a2f1ea2fb72e1c6c8701))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
  :named @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
  :named @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
  :named @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
  :named @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b1d19268ee005db70d79125407c35261))
  :named @kick_partial_app_b1d19268ee005db70d79125407c35261))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c5d68eb3438047083f46dbafca626914))
  :named @kick_partial_app_c5d68eb3438047083f46dbafca626914))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
  :named @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
; interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.2))
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.PCM.symrel @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x1 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x1 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x1 @x3 @x5 @x6 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.2))
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_68eb49983b98293f29fd2345005573ce @u1))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
          (HasType @x4 (Tm_refine_a423178f66df7d3425e096326839d148 @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.2))
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_68eb49983b98293f29fd2345005573ce @u1)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 116 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x6 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid data_elim_FStar.PCM.Mkpcm_))
  :named data_elim_FStar.PCM.Mkpcm_))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x2 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x2))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm_@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm_@tok))
; Equation for FStar.PCM.lem_assoc_l
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_l))
  :named equation_FStar.PCM.lem_assoc_l))
; Equation for FStar.PCM.lem_assoc_r
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_r))
  :named equation_FStar.PCM.lem_assoc_r))
; Equation for FStar.PCM.lem_commutative
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.lem_commutative @u0 @x1 @x2)
     (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_commutative))
  :named equation_FStar.PCM.lem_commutative))
; Equation for Pulse.Lib.PCM.Fraction.compose
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          (FStar.Pervasives.Native.option
           @u0
           (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm))
          (FStar.Pervasives.Native.option
           @u0
           (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm))
          @x2
          @x3)))
      (ite
       (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
       (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)
       (ite
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
        (ite
         (and
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (FStar.Pervasives.Native.Some
          @u0
          (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           @u0
           U_zero
           @x1
           PulseCore.FractionalPermission.perm
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
           (FStar.Real.op_Plus_Dot
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))))
         Tm_unit)))))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.Fraction.compose))
  :named equation_Pulse.Lib.PCM.Fraction.compose))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3))
     (and
      (is-FStar.PCM.Mkpcm_ @x1)
      (= @u2 (FStar.PCM.Mkpcm__@0 @x1))
      (= @x3 (FStar.PCM.Mkpcm__@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm_))
  :named fuel_guarded_inversion_FStar.PCM.pcm_))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0)
     (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__op@tok @u0)
     (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Fraction.compose@tok @u0)
     (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0))
    :pattern ((Pulse.Lib.PCM.Fraction.compose@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Fraction.compose))
  :named function_token_typing_Pulse.Lib.PCM.Fraction.compose))
; haseq for Tm_refine_008234c63858379db49cc5ea2545247b
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_008234c63858379db49cc5ea2545247b))
  :named haseqTm_refine_008234c63858379db49cc5ea2545247b))
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
; haseq for Tm_refine_a423178f66df7d3425e096326839d148
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2))))
    :qid haseqTm_refine_a423178f66df7d3425e096326839d148))
  :named haseqTm_refine_a423178f66df7d3425e096326839d148))
; haseq for Tm_refine_b36aec17ab518ffeb2440b8fbbd36093
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; haseq for Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; haseq for Tm_refine_b8db5a672f5081a8d8af76d8f5919128
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
; haseq for Tm_refine_e999f29571cb29862018b18f47c1eeaf
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
; haseq for Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm_@tok @u0))
     :pattern ((FStar.PCM.pcm_@tok @u0))
     :qid kinding_FStar.PCM.pcm_@tok))
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm_ @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm_ @u0 @x1))
     :qid kinding_FStar.PCM.pcm_@tok.1)))
  :named kinding_FStar.PCM.pcm_@tok))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce))
  :named kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.Mkpcm__@composable @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@composable))
  :named proj_equation_FStar.PCM.Mkpcm__@composable))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@0 (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@0))
  :named projection_inverse_FStar.PCM.Mkpcm__@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@a (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@a))
  :named projection_inverse_FStar.PCM.Mkpcm__@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@composable (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@composable))
  :named projection_inverse_FStar.PCM.Mkpcm__@composable))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@one (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@one))
  :named projection_inverse_FStar.PCM.Mkpcm__@one))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@op (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@op))
  :named projection_inverse_FStar.PCM.Mkpcm__@op))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(56,2-59,46)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(56,2-56,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6)))
           ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(56,2-56,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
               @x5))
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
      (Valid
       ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(38,4-38,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(38,4-38,9)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(38,4-38,9)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             @x6)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
             @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x6)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(45,2-47,48)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(45,2-45,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7))
           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(45,2-45,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid subterm_ordering_FStar.PCM.Mkpcm_))
  :named subterm_ordering_FStar.PCM.Mkpcm_))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.PCM.Fraction.compose.1))
    :pattern ((Pulse.Lib.PCM.Fraction.compose@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Fraction.compose))
  :named token_correspondence_Pulse.Lib.PCM.Fraction.compose))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.symrel @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named typing_FStar.PCM.__proj__Mkpcm___item__composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) @x1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__one))
  :named typing_FStar.PCM.__proj__Mkpcm___item__one))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
      (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u0 @x2)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named typing_FStar.PCM.__proj__Mkpcm___item__op))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_l))
  :named typing_FStar.PCM.lem_assoc_l))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_r))
  :named typing_FStar.PCM.lem_assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_commutative @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_commutative))
  :named typing_FStar.PCM.lem_commutative))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
      (HasType @x3 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (HasType
      (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.Fraction.compose))
  :named typing_Pulse.Lib.PCM.Fraction.compose))
(push) ;; push{1
; universe local constant
(declare-fun uu___141 () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_141ac4eec94677283cd087fbba85910a))
  :named @kick_partial_app_141ac4eec94677283cd087fbba85910a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c0f316d30578b65c619d048d111a8a89))
  :named @kick_partial_app_c0f316d30578b65c619d048d111a8a89))
(declare-fun Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f))
  :named refinement_kinding_Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
          (FStar.PCM.Mkpcm_
           @u2
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
           (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
           (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
           (FStar.Pervasives.Native.None
            @u2
            (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
         @x4)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f))
  :named refinement_interpretation_Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f))
; haseq for Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f @u0 @x1 @x2))))
    :qid haseqTm_refine_2744aa81d5d582ef8bb1e7537ad43b4f))
  :named haseqTm_refine_2744aa81d5d582ef8bb1e7537ad43b4f))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_6409bfedb6e9bb42a976f49382f1b9ac))
  :named @kick_partial_app_6409bfedb6e9bb42a976f49382f1b9ac))









(declare-fun Tm_refine_78092db9c3b823212ef29ba4e915cc63 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_78092db9c3b823212ef29ba4e915cc63 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_78092db9c3b823212ef29ba4e915cc63 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_78092db9c3b823212ef29ba4e915cc63))
  :named refinement_kinding_Tm_refine_78092db9c3b823212ef29ba4e915cc63))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_78092db9c3b823212ef29ba4e915cc63 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
          (FStar.PCM.Mkpcm_
           @u2
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
           (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
           (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
           (FStar.Pervasives.Native.None
            @u2
            (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
         @x4)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
          (FStar.PCM.Mkpcm_
           @u2
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
           (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
           (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
           (FStar.Pervasives.Native.None
            @u2
            (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
         @x5)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__op@tok @u2)
            (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
           (FStar.PCM.Mkpcm_
            @u2
            (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
            (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
            (FStar.Pervasives.Native.None
             @u2
             (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
          @x4)
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_78092db9c3b823212ef29ba4e915cc63 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_78092db9c3b823212ef29ba4e915cc63))
  :named refinement_interpretation_Tm_refine_78092db9c3b823212ef29ba4e915cc63))
; haseq for Tm_refine_78092db9c3b823212ef29ba4e915cc63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_78092db9c3b823212ef29ba4e915cc63 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_78092db9c3b823212ef29ba4e915cc63 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_78092db9c3b823212ef29ba4e915cc63))
  :named haseqTm_refine_78092db9c3b823212ef29ba4e915cc63))





















(declare-fun Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7))
  :named refinement_kinding_Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
          (FStar.PCM.Mkpcm_
           @u2
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
           (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
           (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
           (FStar.Pervasives.Native.None
            @u2
            (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
         @x4)
        @x5))
      ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
          (FStar.PCM.Mkpcm_
           @u2
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
           (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
           (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
           (FStar.Pervasives.Native.None
            @u2
            (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok @u2)
             (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
            (FStar.PCM.Mkpcm_
             @u2
             (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
             (Pulse.Lib.PCM.Fraction.composable @u2 @x3)
             (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u2) @x3)
             (FStar.Pervasives.Native.None
              @u2
              (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))))
           @x4)
          @x5))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7))
  :named refinement_interpretation_Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7))
; haseq for Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2b7a80ca8f2222a5bc642a76db64ead7))
  :named haseqTm_refine_2b7a80ca8f2222a5bc642a76db64ead7))




























(declare-fun Tm_abs_07d5acbc985147da0cee56f1b0e3f91c (Universe Term) Term)
; tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c.1)))
    :pattern ((Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
    :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))







(declare-fun Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 (Universe Term) Term)
; tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35.1)))
    :pattern ((Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
    :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
; interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))



(declare-fun Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 (Universe Term) Term)
; tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (IsTotFun (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :pattern ((Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :qid tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   (forall (_: Pulse.Lib.PCM.Fraction.fractional a)
;       (_:
;       y:
;       Pulse.Lib.PCM.Fraction.fractional a
;         { (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;               Pulse.Lib.PCM.Fraction.compose
;               FStar.Pervasives.Native.None)
;             .composable _
;             y }).
;       (* - Could not prove post-condition *)
;       forall (p: Prims.pure_post Prims.unit).
;         (forall (pure_result: Prims.unit).
;             (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                 Pulse.Lib.PCM.Fraction.compose
;                 FStar.Pervasives.Native.None)
;               .op _
;               _ ==
;             (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                 Pulse.Lib.PCM.Fraction.compose
;                 FStar.Pervasives.Native.None)
;               .op _
;               _ ==>
;             p pure_result) ==>
;         (forall (any_result: Prims.unit). p any_result)) /\
;   (forall (any_result:
;       FStar.PCM.lem_commutative (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;             Pulse.Lib.PCM.Fraction.compose
;             FStar.Pervasives.Native.None)).
;       (fun _ _ -> ()) == any_result ==>
;       (forall (_: Pulse.Lib.PCM.Fraction.fractional a)
;           (_: Pulse.Lib.PCM.Fraction.fractional a)
;           (_:
;           z:
;           Pulse.Lib.PCM.Fraction.fractional a
;             { (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                   Pulse.Lib.PCM.Fraction.compose
;                   FStar.Pervasives.Native.None)
;                 .composable _
;                 z /\
;               (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                   Pulse.Lib.PCM.Fraction.compose
;                   FStar.Pervasives.Native.None)
;                 .composable _
;                 ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                       Pulse.Lib.PCM.Fraction.compose
;                       FStar.Pervasives.Native.None)
;                     .op _
;                     z) }).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit).
;                 (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                     Pulse.Lib.PCM.Fraction.compose
;                     FStar.Pervasives.Native.None)
;                   .composable _
;                   _ /\
;                 (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                     Pulse.Lib.PCM.Fraction.compose
;                     FStar.Pervasives.Native.None)
;                   .composable ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .op _
;                       _)
;                   _ /\
;                 (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                     Pulse.Lib.PCM.Fraction.compose
;                     FStar.Pervasives.Native.None)
;                   .op _
;                   ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .op _
;                       _) ==
;                 (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                     Pulse.Lib.PCM.Fraction.compose
;                     FStar.Pervasives.Native.None)
;                   .op ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .op _
;                       _)
;                   _ ==>
;                 p pure_result) ==>
;             (forall (any_result: Prims.unit). p any_result)) /\
;       (forall (any_result:
;           FStar.PCM.lem_assoc_l (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                 Pulse.Lib.PCM.Fraction.compose
;                 FStar.Pervasives.Native.None)).
;           (fun _ _ _ -> ()) == any_result ==>
;           (forall (_: Pulse.Lib.PCM.Fraction.fractional a)
;               (_: Pulse.Lib.PCM.Fraction.fractional a)
;               (_:
;               z:
;               Pulse.Lib.PCM.Fraction.fractional a
;                 { (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                       Pulse.Lib.PCM.Fraction.compose
;                       FStar.Pervasives.Native.None)
;                     .composable _
;                     _ /\
;                   (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                       Pulse.Lib.PCM.Fraction.compose
;                       FStar.Pervasives.Native.None)
;                     .composable ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                           Pulse.Lib.PCM.Fraction.compose
;                           FStar.Pervasives.Native.None)
;                         .op _
;                         _)
;                     z }).
;               (* - Could not prove post-condition *)
;               forall (p: Prims.pure_post Prims.unit).
;                 (forall (pure_result: Prims.unit).
;                     (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .composable _
;                       _ /\
;                     (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .composable _
;                       ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                             Pulse.Lib.PCM.Fraction.compose
;                             FStar.Pervasives.Native.None)
;                           .op _
;                           _) /\
;                     (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .op _
;                       ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                             Pulse.Lib.PCM.Fraction.compose
;                             FStar.Pervasives.Native.None)
;                           .op _
;                           _) ==
;                     (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                         Pulse.Lib.PCM.Fraction.compose
;                         FStar.Pervasives.Native.None)
;                       .op ((FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                             Pulse.Lib.PCM.Fraction.compose
;                             FStar.Pervasives.Native.None)
;                           .op _
;                           _)
;                       _ ==>
;                     p pure_result) ==>
;                 (forall (any_result: Prims.unit). p any_result)) /\
;           (forall (any_result:
;               FStar.PCM.lem_assoc_r (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                     Pulse.Lib.PCM.Fraction.compose
;                     FStar.Pervasives.Native.None)).
;               (fun _ _ _ -> ()) == any_result ==>
;               (forall (_: Pulse.Lib.PCM.Fraction.fractional a).
;                   (* - Could not prove post-condition *)
;                   forall (p: Prims.pure_post Prims.unit).
;                     (forall (pure_result: Prims.unit).
;                         (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                             Pulse.Lib.PCM.Fraction.compose
;                             FStar.Pervasives.Native.None)
;                           .composable _
;                           (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                               Pulse.Lib.PCM.Fraction.compose
;                               FStar.Pervasives.Native.None)
;                             .one /\
;                         (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                             Pulse.Lib.PCM.Fraction.compose
;                             FStar.Pervasives.Native.None)
;                           .op _
;                           (FStar.PCM.Mkpcm' Pulse.Lib.PCM.Fraction.composable
;                               Pulse.Lib.PCM.Fraction.compose
;                               FStar.Pervasives.Native.None)
;                             .one ==
;                         _ ==>
;                         p pure_result) ==>
;                     (forall (any_result: Prims.unit). p any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_frac’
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
      (HasType @x0 (Tm_type uu___141))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (and
       ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
           (HasType @x2 (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f uu___141 @x0 @x1)))
          ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (or label_1 (HasType @x4 Prims.unit))
                  ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                  (or
                   label_2
                   ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                       (FStar.PCM.Mkpcm_
                        uu___141
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                        (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                        (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                        (FStar.Pervasives.Native.None
                         uu___141
                         (FStar.Pervasives.Native.tuple2
                          uu___141
                          U_zero
                          @x0
                          PulseCore.FractionalPermission.perm))))
                      @x1)
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                       (FStar.PCM.Mkpcm_
                        uu___141
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                        (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                        (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                        (FStar.Pervasives.Native.None
                         uu___141
                         (FStar.Pervasives.Native.tuple2
                          uu___141
                          U_zero
                          @x0
                          PulseCore.FractionalPermission.perm))))
                      @x2)
                     @x1))))
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                  (ApplyTT @x3 @x4)))
                :pattern
                 (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                   (ApplyTT @x3 @x4)))
                :qid @query.3)))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                 (ApplyTT @x3 @x4)))
               :qid @query.4)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.PCM.lem_commutative
             uu___141
             (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
             (FStar.PCM.Mkpcm_
              uu___141
              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
              (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
              (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
              (FStar.Pervasives.Native.None
               uu___141
               (FStar.Pervasives.Native.tuple2
                uu___141
                U_zero
                @x0
                PulseCore.FractionalPermission.perm)))))
           ;; def=FStar.PCM.fst(71,2-71,6); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
           (= (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 uu___141 @x0) @x1))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
          (and
           ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
           (forall ((@x2 Term) (@x3 Term) (@x4 Term))
            (! (implies
              (and
               (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
               (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
               (HasType @x4 (Tm_refine_78092db9c3b823212ef29ba4e915cc63 uu___141 @x0 @x3 @x2)))
              ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (or label_3 (HasType @x6 Prims.unit))
                      ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (or
                       label_4
                       ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (Valid
                        ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          @x2)
                         @x3)))
                      ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (or
                       label_5
                       ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (Valid
                        ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                             (FStar.PCM.Mkpcm_
                              uu___141
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                              (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                              (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                              (FStar.Pervasives.Native.None
                               uu___141
                               (FStar.Pervasives.Native.tuple2
                                uu___141
                                U_zero
                                @x0
                                PulseCore.FractionalPermission.perm))))
                            @x2)
                           @x3))
                         @x4)))
                      ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (or
                       label_6
                       ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (=
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          @x2)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                             (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                            (FStar.PCM.Mkpcm_
                             uu___141
                             (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                             (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                             (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                             (FStar.Pervasives.Native.None
                              uu___141
                              (FStar.Pervasives.Native.tuple2
                               uu___141
                               U_zero
                               @x0
                               PulseCore.FractionalPermission.perm))))
                           @x3)
                          @x4))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                             (FStar.PCM.Mkpcm_
                              uu___141
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                              (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                              (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                              (FStar.Pervasives.Native.None
                               uu___141
                               (FStar.Pervasives.Native.tuple2
                                uu___141
                                U_zero
                                @x0
                                PulseCore.FractionalPermission.perm))))
                            @x2)
                           @x3))
                         @x4))))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (ApplyTT @x5 @x6)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (ApplyTT @x5 @x6)))
                    :qid @query.8)))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                     (ApplyTT @x5 @x6)))
                   :qid @query.9)))
                :qid @query.7)))
             :qid @query.6))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.PCM.lem_assoc_l
                 uu___141
                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                 (FStar.PCM.Mkpcm_
                  uu___141
                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                  (FStar.Pervasives.Native.None
                   uu___141
                   (FStar.Pervasives.Native.tuple2
                    uu___141
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm)))))
               ;; def=FStar.PCM.fst(72,2-72,7); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
               (= (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 uu___141 @x0) @x2))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
              (and
               ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
               (forall ((@x3 Term) (@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                   (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                   (HasType @x5 (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 uu___141 @x0 @x3 @x4)))
                  ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (or label_7 (HasType @x7 Prims.unit))
                          ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (or
                           label_8
                           ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (Valid
                            ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              @x4)
                             @x5)))
                          ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (or
                           label_9
                           ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (Valid
                            ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                (FStar.PCM.Mkpcm_
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                 (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                 (FStar.Pervasives.Native.None
                                  uu___141
                                  (FStar.Pervasives.Native.tuple2
                                   uu___141
                                   U_zero
                                   @x0
                                   PulseCore.FractionalPermission.perm))))
                               @x4)
                              @x5))))
                          ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (or
                           label_10
                           ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (=
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                (FStar.PCM.Mkpcm_
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                 (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                 (FStar.Pervasives.Native.None
                                  uu___141
                                  (FStar.Pervasives.Native.tuple2
                                   uu___141
                                   U_zero
                                   @x0
                                   PulseCore.FractionalPermission.perm))))
                               @x4)
                              @x5))
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                 (FStar.PCM.Mkpcm_
                                  uu___141
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                  (FStar.Pervasives.Native.None
                                   uu___141
                                   (FStar.Pervasives.Native.tuple2
                                    uu___141
                                    U_zero
                                    @x0
                                    PulseCore.FractionalPermission.perm))))
                                @x3)
                               @x4))
                             @x5))))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (ApplyTT @x6 @x7)))
                        :pattern
                         (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (ApplyTT @x6 @x7)))
                        :qid @query.13)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                         (ApplyTT @x6 @x7)))
                       :qid @query.14)))
                    :qid @query.12)))
                 :qid @query.11))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (FStar.PCM.lem_assoc_r
                     uu___141
                     (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                     (FStar.PCM.Mkpcm_
                      uu___141
                      (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                      (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                      (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                      (FStar.Pervasives.Native.None
                       uu___141
                       (FStar.Pervasives.Native.tuple2
                        uu___141
                        U_zero
                        @x0
                        PulseCore.FractionalPermission.perm)))))
                   ;; def=FStar.PCM.fst(73,2-73,9); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                   (= (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c uu___141 @x0) @x3))
                  ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                     ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (or label_11 (HasType @x6 Prims.unit))
                             ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (or
                              label_12
                              ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                              (Valid
                               ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                  (FStar.PCM.Mkpcm_
                                   uu___141
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                   (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                   (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                   (FStar.Pervasives.Native.None
                                    uu___141
                                    (FStar.Pervasives.Native.tuple2
                                     uu___141
                                     U_zero
                                     @x0
                                     PulseCore.FractionalPermission.perm))))
                                 @x4)
                                (FStar.PCM.__proj__Mkpcm___item__one
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (FStar.PCM.Mkpcm_
                                  uu___141
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                  (FStar.Pervasives.Native.None
                                   uu___141
                                   (FStar.Pervasives.Native.tuple2
                                    uu___141
                                    U_zero
                                    @x0
                                    PulseCore.FractionalPermission.perm)))))))
                             ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (or
                              label_13
                              ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                              (=
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                  (FStar.PCM.Mkpcm_
                                   uu___141
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                   (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                   (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                   (FStar.Pervasives.Native.None
                                    uu___141
                                    (FStar.Pervasives.Native.tuple2
                                     uu___141
                                     U_zero
                                     @x0
                                     PulseCore.FractionalPermission.perm))))
                                 @x4)
                                (FStar.PCM.__proj__Mkpcm___item__one
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (FStar.PCM.Mkpcm_
                                  uu___141
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                  (FStar.Pervasives.Native.None
                                   uu___141
                                   (FStar.Pervasives.Native.tuple2
                                    uu___141
                                    U_zero
                                    @x0
                                    PulseCore.FractionalPermission.perm)))))
                               @x4)))
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (ApplyTT @x5 @x6)))
                           :pattern
                            (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                              (ApplyTT @x5 @x6)))
                           :qid @query.18)))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 Prims.unit)
                           ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                            (ApplyTT @x5 @x6)))
                          :qid @query.19)))
                       :qid @query.17)))
                    :qid @query.16)))
                 :qid @query.15))))
             :qid @query.10))))
         :qid @query.5))))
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

; QUERY ID: (Pulse.Lib.PCM.Fraction.pcm_frac, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type uu___141))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (and
       ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
           (HasType @x2 (Tm_refine_2744aa81d5d582ef8bb1e7537ad43b4f uu___141 @x0 @x1)))
          ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (or label_1 (HasType @x4 Prims.unit))
                  ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                  (or
                   label_2
                   ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                       (FStar.PCM.Mkpcm_
                        uu___141
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                        (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                        (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                        (FStar.Pervasives.Native.None
                         uu___141
                         (FStar.Pervasives.Native.tuple2
                          uu___141
                          U_zero
                          @x0
                          PulseCore.FractionalPermission.perm))))
                      @x1)
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                       (FStar.PCM.Mkpcm_
                        uu___141
                        (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                        (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                        (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                        (FStar.Pervasives.Native.None
                         uu___141
                         (FStar.Pervasives.Native.tuple2
                          uu___141
                          U_zero
                          @x0
                          PulseCore.FractionalPermission.perm))))
                      @x2)
                     @x1))))
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                  (ApplyTT @x3 @x4)))
                :pattern
                 (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
                   (ApplyTT @x3 @x4)))
                :qid @query.3)))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                 (ApplyTT @x3 @x4)))
               :qid @query.4)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (FStar.PCM.lem_commutative
             uu___141
             (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
             (FStar.PCM.Mkpcm_
              uu___141
              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
              (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
              (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
              (FStar.Pervasives.Native.None
               uu___141
               (FStar.Pervasives.Native.tuple2
                uu___141
                U_zero
                @x0
                PulseCore.FractionalPermission.perm)))))
           ;; def=FStar.PCM.fst(71,2-71,6); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
           (= (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 uu___141 @x0) @x1))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
          (and
           ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
           (forall ((@x2 Term) (@x3 Term) (@x4 Term))
            (! (implies
              (and
               (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
               (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
               (HasType @x4 (Tm_refine_78092db9c3b823212ef29ba4e915cc63 uu___141 @x0 @x3 @x2)))
              ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (or label_3 (HasType @x6 Prims.unit))
                      ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (or
                       label_4
                       ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (Valid
                        ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          @x2)
                         @x3)))
                      ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (or
                       label_5
                       ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (Valid
                        ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                             (FStar.PCM.Mkpcm_
                              uu___141
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                              (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                              (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                              (FStar.Pervasives.Native.None
                               uu___141
                               (FStar.Pervasives.Native.tuple2
                                uu___141
                                U_zero
                                @x0
                                PulseCore.FractionalPermission.perm))))
                            @x2)
                           @x3))
                         @x4)))
                      ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (or
                       label_6
                       ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (=
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          @x2)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                             (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                            (FStar.PCM.Mkpcm_
                             uu___141
                             (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                             (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                             (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                             (FStar.Pervasives.Native.None
                              uu___141
                              (FStar.Pervasives.Native.tuple2
                               uu___141
                               U_zero
                               @x0
                               PulseCore.FractionalPermission.perm))))
                           @x3)
                          @x4))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                           (FStar.PCM.Mkpcm_
                            uu___141
                            (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                            (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                            (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                            (FStar.Pervasives.Native.None
                             uu___141
                             (FStar.Pervasives.Native.tuple2
                              uu___141
                              U_zero
                              @x0
                              PulseCore.FractionalPermission.perm))))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                             (FStar.PCM.Mkpcm_
                              uu___141
                              (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                              (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                              (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                              (FStar.Pervasives.Native.None
                               uu___141
                               (FStar.Pervasives.Native.tuple2
                                uu___141
                                U_zero
                                @x0
                                PulseCore.FractionalPermission.perm))))
                            @x2)
                           @x3))
                         @x4))))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (ApplyTT @x5 @x6)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
                       (ApplyTT @x5 @x6)))
                    :qid @query.8)))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                     (ApplyTT @x5 @x6)))
                   :qid @query.9)))
                :qid @query.7)))
             :qid @query.6))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.PCM.lem_assoc_l
                 uu___141
                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                 (FStar.PCM.Mkpcm_
                  uu___141
                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                  (FStar.Pervasives.Native.None
                   uu___141
                   (FStar.Pervasives.Native.tuple2
                    uu___141
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm)))))
               ;; def=FStar.PCM.fst(72,2-72,7); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
               (= (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 uu___141 @x0) @x2))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
              (and
               ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
               (forall ((@x3 Term) (@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                   (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                   (HasType @x5 (Tm_refine_2b7a80ca8f2222a5bc642a76db64ead7 uu___141 @x0 @x3 @x4)))
                  ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (or label_7 (HasType @x7 Prims.unit))
                          ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (or
                           label_8
                           ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (Valid
                            ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              @x4)
                             @x5)))
                          ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (or
                           label_9
                           ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (Valid
                            ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                (FStar.PCM.Mkpcm_
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                 (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                 (FStar.Pervasives.Native.None
                                  uu___141
                                  (FStar.Pervasives.Native.tuple2
                                   uu___141
                                   U_zero
                                   @x0
                                   PulseCore.FractionalPermission.perm))))
                               @x4)
                              @x5))))
                          ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (or
                           label_10
                           ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (=
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                (FStar.PCM.Mkpcm_
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                 (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                 (FStar.Pervasives.Native.None
                                  uu___141
                                  (FStar.Pervasives.Native.tuple2
                                   uu___141
                                   U_zero
                                   @x0
                                   PulseCore.FractionalPermission.perm))))
                               @x4)
                              @x5))
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                               (FStar.PCM.Mkpcm_
                                uu___141
                                (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                (FStar.Pervasives.Native.None
                                 uu___141
                                 (FStar.Pervasives.Native.tuple2
                                  uu___141
                                  U_zero
                                  @x0
                                  PulseCore.FractionalPermission.perm))))
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                 (FStar.PCM.Mkpcm_
                                  uu___141
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                  (FStar.Pervasives.Native.None
                                   uu___141
                                   (FStar.Pervasives.Native.tuple2
                                    uu___141
                                    U_zero
                                    @x0
                                    PulseCore.FractionalPermission.perm))))
                                @x3)
                               @x4))
                             @x5))))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (ApplyTT @x6 @x7)))
                        :pattern
                         (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
                           (ApplyTT @x6 @x7)))
                        :qid @query.13)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                         (ApplyTT @x6 @x7)))
                       :qid @query.14)))
                    :qid @query.12)))
                 :qid @query.11))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (FStar.PCM.lem_assoc_r
                     uu___141
                     (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                     (FStar.PCM.Mkpcm_
                      uu___141
                      (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                      (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                      (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                      (FStar.Pervasives.Native.None
                       uu___141
                       (FStar.Pervasives.Native.tuple2
                        uu___141
                        U_zero
                        @x0
                        PulseCore.FractionalPermission.perm)))))
                   ;; def=FStar.PCM.fst(73,2-73,9); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                   (= (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c uu___141 @x0) @x3))
                  ;; def=Pulse.Lib.PCM.Fraction.fst(38,2-47,26); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                     ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (or label_11 (HasType @x6 Prims.unit))
                             ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (or
                              label_12
                              ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                              (Valid
                               ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___141)
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                  (FStar.PCM.Mkpcm_
                                   uu___141
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                   (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                   (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                   (FStar.Pervasives.Native.None
                                    uu___141
                                    (FStar.Pervasives.Native.tuple2
                                     uu___141
                                     U_zero
                                     @x0
                                     PulseCore.FractionalPermission.perm))))
                                 @x4)
                                (FStar.PCM.__proj__Mkpcm___item__one
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (FStar.PCM.Mkpcm_
                                  uu___141
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                  (FStar.Pervasives.Native.None
                                   uu___141
                                   (FStar.Pervasives.Native.tuple2
                                    uu___141
                                    U_zero
                                    @x0
                                    PulseCore.FractionalPermission.perm)))))))
                             ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (or
                              label_13
                              ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                              (=
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.PCM.__proj__Mkpcm___item__op@tok uu___141)
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0))
                                  (FStar.PCM.Mkpcm_
                                   uu___141
                                   (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                   (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                   (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                   (FStar.Pervasives.Native.None
                                    uu___141
                                    (FStar.Pervasives.Native.tuple2
                                     uu___141
                                     U_zero
                                     @x0
                                     PulseCore.FractionalPermission.perm))))
                                 @x4)
                                (FStar.PCM.__proj__Mkpcm___item__one
                                 uu___141
                                 (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                 (FStar.PCM.Mkpcm_
                                  uu___141
                                  (Pulse.Lib.PCM.Fraction.fractional uu___141 @x0)
                                  (Pulse.Lib.PCM.Fraction.composable uu___141 @x0)
                                  (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok uu___141) @x0)
                                  (FStar.Pervasives.Native.None
                                   uu___141
                                   (FStar.Pervasives.Native.tuple2
                                    uu___141
                                    U_zero
                                    @x0
                                    PulseCore.FractionalPermission.perm)))))
                               @x4)))
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (ApplyTT @x5 @x6)))
                           :pattern
                            (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
                              (ApplyTT @x5 @x6)))
                           :qid @query.18)))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 Prims.unit)
                           ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
                            (ApplyTT @x5 @x6)))
                          :qid @query.19)))
                       :qid @query.17)))
                    :qid @query.16)))
                 :qid @query.15))))
             :qid @query.10))))
         :qid @query.5))))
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

; QUERY ID: (Pulse.Lib.PCM.Fraction.pcm_frac, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm_@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc_r (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@comm (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@is_unit (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@p (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@refine (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.pcm_frac (Universe Term) Term)
(declare-fun Tm_abs_07d5acbc985147da0cee56f1b0e3f91c (Universe Term) Term)
(declare-fun Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac (Universe Term) Term)
(declare-fun Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 (Universe Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 (Universe Term) Term)
(declare-fun Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 (Universe Term) Term)
; _: fractional a -> prop
(declare-fun Tm_arrow_261547a6f0b679477df69b0d911435bb (Universe Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 167)
  (=
   __@x0
   (FStar.PCM.Mkpcm
    (FStar.PCM.Mkpcm_@0 __@x0)
    (FStar.PCM.Mkpcm_@a __@x0)
    (FStar.PCM.Mkpcm_@p __@x0)
    (FStar.PCM.Mkpcm_@comm __@x0)
    (FStar.PCM.Mkpcm_@assoc __@x0)
    (FStar.PCM.Mkpcm_@assoc_r __@x0)
    (FStar.PCM.Mkpcm_@is_unit __@x0)
    (FStar.PCM.Mkpcm_@refine __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_06ee0e26d59f1a6f376629162075733c))
  :named @kick_partial_app_06ee0e26d59f1a6f376629162075733c))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_14c7a0f25f2128a002d2a4de119c1f01))
  :named @kick_partial_app_14c7a0f25f2128a002d2a4de119c1f01))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_d39bea7968145910b8a70b63e9b06a4f))
  :named @kick_partial_app_d39bea7968145910b8a70b63e9b06a4f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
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
; interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_261547a6f0b679477df69b0d911435bb @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_261547a6f0b679477df69b0d911435bb @u1 @x2)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 167 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x9))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x9 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x9 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x9 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x9 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid data_elim_FStar.PCM.Mkpcm))
  :named data_elim_FStar.PCM.Mkpcm))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x2 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x2 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x2 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm@tok))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.lem_is_unit
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_is_unit))
  :named equation_FStar.PCM.lem_is_unit))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; Equation for Pulse.Lib.PCM.Fraction.pcm_frac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(37,4-37,12); use=Pulse.Lib.PCM.Fraction.fst(37,4-37,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
     (FStar.PCM.Mkpcm
      @u0
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
      (FStar.PCM.Mkpcm_
       @u0
       (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
       (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
       (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1)
       (FStar.Pervasives.Native.None
        @u0
        (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
      (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1)
      (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1)
      (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1)
      (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u0 @x1)
      (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.pcm_frac))
  :named equation_Pulse.Lib.PCM.Fraction.pcm_frac))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3))
     (and (is-FStar.PCM.Mkpcm @x1) (= @u2 (FStar.PCM.Mkpcm_@0 @x1)) (= @x3 (FStar.PCM.Mkpcm_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm))
  :named fuel_guarded_inversion_FStar.PCM.pcm))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
; haseq for Tm_refine_b12092c65c1c48799fb8f0642b431935
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
  :named haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
; interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(47,21-47,25); use=Pulse.Lib.PCM.Fraction.fst(47,21-47,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u1 @x2) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u1 @x2) @x0))
    :qid interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
  :named interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
; interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(46,22-46,24); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u1 @x2) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277))
  :named interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
; interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm@tok @u0))
     :pattern ((FStar.PCM.pcm@tok @u0))
     :qid kinding_FStar.PCM.pcm@tok))
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm @u0 @x1))
     :qid kinding_FStar.PCM.pcm@tok.1)))
  :named kinding_FStar.PCM.pcm@tok))
; kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb))
  :named kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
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
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@0 (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @u0)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@0))
  :named projection_inverse_FStar.PCM.Mkpcm_@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@a (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x1)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@a))
  :named projection_inverse_FStar.PCM.Mkpcm_@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x4)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc_r (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x5)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@comm (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x3)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@comm))
  :named projection_inverse_FStar.PCM.Mkpcm_@comm))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@is_unit (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x6)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@is_unit))
  :named projection_inverse_FStar.PCM.Mkpcm_@is_unit))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@p (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x2)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@p))
  :named projection_inverse_FStar.PCM.Mkpcm_@p))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@refine (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x7)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@refine))
  :named projection_inverse_FStar.PCM.Mkpcm_@refine))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(64,2-65,27)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(64,2-64,7)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
           (Valid
            ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4)))
           ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(64,2-64,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4))
            @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid subterm_ordering_FStar.PCM.Mkpcm))
  :named subterm_ordering_FStar.PCM.Mkpcm))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm@tok @u0) @x1) (FStar.PCM.pcm @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm@tok))
  :named token_correspondence_FStar.PCM.pcm@tok))
; tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c.1)))
    :pattern ((Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
    :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (IsTotFun (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :pattern ((Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :qid tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35.1)))
    :pattern ((Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
    :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_is_unit))
  :named typing_FStar.PCM.lem_is_unit))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(37,4-37,12); use=Pulse.Lib.PCM.Fraction.fst(37,4-37,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
      (FStar.PCM.pcm @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.pcm_frac))
  :named typing_Pulse.Lib.PCM.Fraction.pcm_frac))
; typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(47,21-47,25); use=Pulse.Lib.PCM.Fraction.fst(47,21-47,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1)
     (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1))
    :pattern ((Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1))
    :qid typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
  :named typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
(push) ;; push{1
; universe local constant
(declare-fun uu___89 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e0b158257bb02dfb8930a35612ba226c))
  :named @kick_partial_app_e0b158257bb02dfb8930a35612ba226c))
(declare-fun Tm_refine_414c4eff00bac07a43543353c67755d9 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_414c4eff00bac07a43543353c67755d9))
  :named refinement_kinding_Tm_refine_414c4eff00bac07a43543353c67755d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          (BoxReal 1.0)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_414c4eff00bac07a43543353c67755d9))
  :named refinement_interpretation_Tm_refine_414c4eff00bac07a43543353c67755d9))
; haseq for Tm_refine_414c4eff00bac07a43543353c67755d9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2))))
    :qid haseqTm_refine_414c4eff00bac07a43543353c67755d9))
  :named haseqTm_refine_414c4eff00bac07a43543353c67755d9))

(declare-fun Tm_refine_a0d540a3c0041f42778badb60a96d8be (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named refinement_kinding_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          (BoxReal 1.0)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named refinement_interpretation_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
; haseq for Tm_refine_a0d540a3c0041f42778badb60a96d8be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2))))
    :qid haseqTm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named haseqTm_refine_a0d540a3c0041f42778badb60a96d8be))
; Encoding query formula : forall (a: Type) (v0: FStar.Ghost.erased a) (v1: a).
;   (* - Could not prove post-condition *)
;   forall (_:
;     v:
;     Pulse.Lib.PCM.Fraction.fractional a
;       { Pulse.Lib.PCM.Fraction.pcm_frac.refine v /\
;         FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;           (FStar.Pervasives.Native.Some (v0, 1.0R))
;           v }).
;     (* - Could not prove post-condition *)
;     Pulse.Lib.PCM.Fraction.pcm_frac.refine (FStar.Pervasives.Native.Some (v1, 1.0R)) /\
;     FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;       (FStar.Pervasives.Native.Some (v1, 1.0R))
;       (FStar.Pervasives.Native.Some (v1, 1.0R)) /\
;     (forall (frame:
;         Pulse.Lib.PCM.Fraction.fractional a
;           { FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;               (FStar.Pervasives.Native.Some (v0, 1.0R))
;               frame }).
;         {:pattern
; 
;           FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;             (FStar.Pervasives.Native.Some (v0, 1.0R))
;             frame}
;         FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;           (FStar.Pervasives.Native.Some (v1, 1.0R))
;           frame /\
;         (FStar.PCM.op Pulse.Lib.PCM.Fraction.pcm_frac
;             (FStar.Pervasives.Native.Some (v0, 1.0R))
;             frame ==
;           _ ==>
;           FStar.PCM.op Pulse.Lib.PCM.Fraction.pcm_frac
;             (FStar.Pervasives.Native.Some (v1, 1.0R))
;             frame ==
;           FStar.Pervasives.Native.Some (v1, 1.0R)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_frame_preserving_upd’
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
       (HasType @x0 (Tm_type uu___89))
       (HasType @x1 (FStar.Ghost.erased uu___89 @x0))
       (HasType @x2 @x0))
      ;; def=Pulse.Lib.PCM.Fraction.fst(55,2-55,26); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_414c4eff00bac07a43543353c67755d9 uu___89 @x0 @x1))
         ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
         (and
          ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
          (or
           label_1
           ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
           (Valid
            ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___89)
               (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0))
              (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0))
             (FStar.Pervasives.Native.Some
              uu___89
              (FStar.Pervasives.Native.tuple2 uu___89 U_zero @x0 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___89
               U_zero
               @x0
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0))))))
          ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
          (or
           label_2
           ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
           (Valid
            ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
            (FStar.PCM.compatible
             uu___89
             (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
             (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
             (FStar.Pervasives.Native.Some
              uu___89
              (FStar.Pervasives.Native.tuple2 uu___89 U_zero @x0 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___89
               U_zero
               @x0
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0)))
             (FStar.Pervasives.Native.Some
              uu___89
              (FStar.Pervasives.Native.tuple2 uu___89 U_zero @x0 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___89
               U_zero
               @x0
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0))))))
          ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_a0d540a3c0041f42778badb60a96d8be uu___89 @x0 @x1))
             ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
             (and
              ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
              (or
               label_3
               ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
               (Valid
                ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
                (FStar.PCM.composable
                 uu___89
                 (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
                 (FStar.Pervasives.Native.Some
                  uu___89
                  (FStar.Pervasives.Native.tuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   @x2
                   (BoxReal 1.0)))
                 @x4)))
              (implies
               ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
               (=
                (FStar.PCM.op
                 uu___89
                 (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
                 (FStar.Pervasives.Native.Some
                  uu___89
                  (FStar.Pervasives.Native.tuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   (FStar.Ghost.reveal uu___89 @x0 @x1)
                   (BoxReal 1.0)))
                 @x4)
                @x3)
               ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
               (or
                label_4
                ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
                (=
                 (FStar.PCM.op
                  uu___89
                  (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
                  (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
                  (FStar.Pervasives.Native.Some
                   uu___89
                   (FStar.Pervasives.Native.tuple2
                    uu___89
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm)
                   (FStar.Pervasives.Native.Mktuple2
                    uu___89
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm
                    @x2
                    (BoxReal 1.0)))
                  @x4)
                 (FStar.Pervasives.Native.Some
                  uu___89
                  (FStar.Pervasives.Native.tuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   @x2
                   (BoxReal 1.0))))))))
            :pattern
             ((FStar.PCM.composable
               uu___89
               (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
               (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
               (FStar.Pervasives.Native.Some
                uu___89
                (FStar.Pervasives.Native.tuple2
                 uu___89
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm)
                (FStar.Pervasives.Native.Mktuple2
                 uu___89
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm
                 (FStar.Ghost.reveal uu___89 @x0 @x1)
                 (BoxReal 1.0)))
               @x4))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___89))
       (HasType @x1 (FStar.Ghost.erased uu___89 @x0))
       (HasType @x2 @x0))
      ;; def=Pulse.Lib.PCM.Fraction.fst(55,2-55,26); use=Pulse.Lib.PCM.Fraction.fst(55,2-55,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_414c4eff00bac07a43543353c67755d9 uu___89 @x0 @x1))
         ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
         (and
          ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
          (or
           label_1
           ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
           (Valid
            ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___89)
               (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0))
              (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0))
             (FStar.Pervasives.Native.Some
              uu___89
              (FStar.Pervasives.Native.tuple2 uu___89 U_zero @x0 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___89
               U_zero
               @x0
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0))))))
          ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
          (or
           label_2
           ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
           (Valid
            ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
            (FStar.PCM.compatible
             uu___89
             (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
             (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
             (FStar.Pervasives.Native.Some
              uu___89
              (FStar.Pervasives.Native.tuple2 uu___89 U_zero @x0 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___89
               U_zero
               @x0
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0)))
             (FStar.Pervasives.Native.Some
              uu___89
              (FStar.Pervasives.Native.tuple2 uu___89 U_zero @x0 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___89
               U_zero
               @x0
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0))))))
          ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_a0d540a3c0041f42778badb60a96d8be uu___89 @x0 @x1))
             ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
             (and
              ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
              (or
               label_3
               ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
               (Valid
                ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
                (FStar.PCM.composable
                 uu___89
                 (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
                 (FStar.Pervasives.Native.Some
                  uu___89
                  (FStar.Pervasives.Native.tuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   @x2
                   (BoxReal 1.0)))
                 @x4)))
              (implies
               ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
               (=
                (FStar.PCM.op
                 uu___89
                 (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
                 (FStar.Pervasives.Native.Some
                  uu___89
                  (FStar.Pervasives.Native.tuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   (FStar.Ghost.reveal uu___89 @x0 @x1)
                   (BoxReal 1.0)))
                 @x4)
                @x3)
               ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
               (or
                label_4
                ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
                (=
                 (FStar.PCM.op
                  uu___89
                  (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
                  (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
                  (FStar.Pervasives.Native.Some
                   uu___89
                   (FStar.Pervasives.Native.tuple2
                    uu___89
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm)
                   (FStar.Pervasives.Native.Mktuple2
                    uu___89
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm
                    @x2
                    (BoxReal 1.0)))
                  @x4)
                 (FStar.Pervasives.Native.Some
                  uu___89
                  (FStar.Pervasives.Native.tuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___89
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   @x2
                   (BoxReal 1.0))))))))
            :pattern
             ((FStar.PCM.composable
               uu___89
               (Pulse.Lib.PCM.Fraction.fractional uu___89 @x0)
               (Pulse.Lib.PCM.Fraction.pcm_frac uu___89 @x0)
               (FStar.Pervasives.Native.Some
                uu___89
                (FStar.Pervasives.Native.tuple2
                 uu___89
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm)
                (FStar.Pervasives.Native.Mktuple2
                 uu___89
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm
                 (FStar.Ghost.reveal uu___89 @x0 @x1)
                 (BoxReal 1.0)))
               @x4))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_414c4eff00bac07a43543353c67755d9 (Universe Term Term) Term)
(declare-fun Tm_refine_a0d540a3c0041f42778badb60a96d8be (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_98ebb9bdef610773fb6a14ebe797332b))
  :named @kick_partial_app_98ebb9bdef610773fb6a14ebe797332b))
; haseq for Tm_refine_414c4eff00bac07a43543353c67755d9
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2))))
    :qid haseqTm_refine_414c4eff00bac07a43543353c67755d9))
  :named haseqTm_refine_414c4eff00bac07a43543353c67755d9))
; haseq for Tm_refine_a0d540a3c0041f42778badb60a96d8be
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2))))
    :qid haseqTm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named haseqTm_refine_a0d540a3c0041f42778badb60a96d8be))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          (BoxReal 1.0)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_414c4eff00bac07a43543353c67755d9))
  :named refinement_interpretation_Tm_refine_414c4eff00bac07a43543353c67755d9))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          (BoxReal 1.0)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named refinement_interpretation_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_414c4eff00bac07a43543353c67755d9))
  :named refinement_kinding_Tm_refine_414c4eff00bac07a43543353c67755d9))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named refinement_kinding_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
(push) ;; push{1
; universe local constant
(declare-fun uu___63 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_2300622486797c9bdc97ced4e71a10bc))
  :named @kick_partial_app_2300622486797c9bdc97ced4e71a10bc))



; Encoding query formula : forall (a: Type) (v0: FStar.Ghost.erased a).
;   (* - Could not prove post-condition *)
;   forall (_:
;     v:
;     Pulse.Lib.PCM.Fraction.fractional a
;       { Pulse.Lib.PCM.Fraction.pcm_frac.refine v /\
;         FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;           (FStar.Pervasives.Native.Some (v0, 1.0R))
;           v }).
;     (* - Could not prove post-condition *)
;     Pulse.Lib.PCM.Fraction.pcm_frac.refine FStar.Pervasives.Native.None /\
;     FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;       FStar.Pervasives.Native.None
;       FStar.Pervasives.Native.None /\
;     (forall (frame:
;         Pulse.Lib.PCM.Fraction.fractional a
;           { FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;               (FStar.Pervasives.Native.Some (v0, 1.0R))
;               frame }).
;         {:pattern
; 
;           FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;             (FStar.Pervasives.Native.Some (v0, 1.0R))
;             frame}
;         FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac FStar.Pervasives.Native.None frame /\
;         (FStar.PCM.op Pulse.Lib.PCM.Fraction.pcm_frac
;             (FStar.Pervasives.Native.Some (v0, 1.0R))
;             frame ==
;           _ ==>
;           FStar.PCM.op Pulse.Lib.PCM.Fraction.pcm_frac FStar.Pervasives.Native.None frame ==
;           FStar.Pervasives.Native.None))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_frame_preserving_upd_none’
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
      (and (HasType @x0 (Tm_type uu___63)) (HasType @x1 (FStar.Ghost.erased uu___63 @x0)))
      ;; def=Pulse.Lib.PCM.Fraction.fst(61,2-61,15); use=Pulse.Lib.PCM.Fraction.fst(61,2-61,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_414c4eff00bac07a43543353c67755d9 uu___63 @x0 @x1))
         ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
         (and
          ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
          (or
           label_1
           ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
           (Valid
            ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___63)
               (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0))
              (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0))
             (FStar.Pervasives.Native.None
              uu___63
              (FStar.Pervasives.Native.tuple2 uu___63 U_zero @x0 PulseCore.FractionalPermission.perm)))))
          ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
          (or
           label_2
           ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
           (Valid
            ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
            (FStar.PCM.compatible
             uu___63
             (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
             (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
             (FStar.Pervasives.Native.None
              uu___63
              (FStar.Pervasives.Native.tuple2 uu___63 U_zero @x0 PulseCore.FractionalPermission.perm))
             (FStar.Pervasives.Native.None
              uu___63
              (FStar.Pervasives.Native.tuple2 uu___63 U_zero @x0 PulseCore.FractionalPermission.perm)))))
          ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_refine_a0d540a3c0041f42778badb60a96d8be uu___63 @x0 @x1))
             ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
             (and
              ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
              (or
               label_3
               ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
               (Valid
                ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
                (FStar.PCM.composable
                 uu___63
                 (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
                 (FStar.Pervasives.Native.None
                  uu___63
                  (FStar.Pervasives.Native.tuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x3)))
              (implies
               ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
               (=
                (FStar.PCM.op
                 uu___63
                 (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
                 (FStar.Pervasives.Native.Some
                  uu___63
                  (FStar.Pervasives.Native.tuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   (FStar.Ghost.reveal uu___63 @x0 @x1)
                   (BoxReal 1.0)))
                 @x3)
                @x2)
               ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
               (or
                label_4
                ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
                (=
                 (FStar.PCM.op
                  uu___63
                  (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
                  (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
                  (FStar.Pervasives.Native.None
                   uu___63
                   (FStar.Pervasives.Native.tuple2
                    uu___63
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  @x3)
                 (FStar.Pervasives.Native.None
                  uu___63
                  (FStar.Pervasives.Native.tuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)))))))
            :pattern
             ((FStar.PCM.composable
               uu___63
               (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
               (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
               (FStar.Pervasives.Native.Some
                uu___63
                (FStar.Pervasives.Native.tuple2
                 uu___63
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm)
                (FStar.Pervasives.Native.Mktuple2
                 uu___63
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm
                 (FStar.Ghost.reveal uu___63 @x0 @x1)
                 (BoxReal 1.0)))
               @x3))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd_none, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type uu___63)) (HasType @x1 (FStar.Ghost.erased uu___63 @x0)))
      ;; def=Pulse.Lib.PCM.Fraction.fst(61,2-61,15); use=Pulse.Lib.PCM.Fraction.fst(61,2-61,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_414c4eff00bac07a43543353c67755d9 uu___63 @x0 @x1))
         ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
         (and
          ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
          (or
           label_1
           ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
           (Valid
            ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___63)
               (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0))
              (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0))
             (FStar.Pervasives.Native.None
              uu___63
              (FStar.Pervasives.Native.tuple2 uu___63 U_zero @x0 PulseCore.FractionalPermission.perm)))))
          ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
          (or
           label_2
           ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
           (Valid
            ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
            (FStar.PCM.compatible
             uu___63
             (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
             (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
             (FStar.Pervasives.Native.None
              uu___63
              (FStar.Pervasives.Native.tuple2 uu___63 U_zero @x0 PulseCore.FractionalPermission.perm))
             (FStar.Pervasives.Native.None
              uu___63
              (FStar.Pervasives.Native.tuple2 uu___63 U_zero @x0 PulseCore.FractionalPermission.perm)))))
          ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_refine_a0d540a3c0041f42778badb60a96d8be uu___63 @x0 @x1))
             ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
             (and
              ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
              (or
               label_3
               ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
               (Valid
                ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
                (FStar.PCM.composable
                 uu___63
                 (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
                 (FStar.Pervasives.Native.None
                  uu___63
                  (FStar.Pervasives.Native.tuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm))
                 @x3)))
              (implies
               ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
               (=
                (FStar.PCM.op
                 uu___63
                 (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
                 (FStar.Pervasives.Native.Some
                  uu___63
                  (FStar.Pervasives.Native.tuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   (FStar.Ghost.reveal uu___63 @x0 @x1)
                   (BoxReal 1.0)))
                 @x3)
                @x2)
               ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
               (or
                label_4
                ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Fraction.fst(61,11-61,15)
                (=
                 (FStar.PCM.op
                  uu___63
                  (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
                  (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
                  (FStar.Pervasives.Native.None
                   uu___63
                   (FStar.Pervasives.Native.tuple2
                    uu___63
                    U_zero
                    @x0
                    PulseCore.FractionalPermission.perm))
                  @x3)
                 (FStar.Pervasives.Native.None
                  uu___63
                  (FStar.Pervasives.Native.tuple2
                   uu___63
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm)))))))
            :pattern
             ((FStar.PCM.composable
               uu___63
               (Pulse.Lib.PCM.Fraction.fractional uu___63 @x0)
               (Pulse.Lib.PCM.Fraction.pcm_frac uu___63 @x0)
               (FStar.Pervasives.Native.Some
                uu___63
                (FStar.Pervasives.Native.tuple2
                 uu___63
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm)
                (FStar.Pervasives.Native.Mktuple2
                 uu___63
                 U_zero
                 @x0
                 PulseCore.FractionalPermission.perm
                 (FStar.Ghost.reveal uu___63 @x0 @x1)
                 (BoxReal 1.0)))
               @x3))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd_none, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;           (FStar.Pervasives.Native.Some (x, 1.0R))
;           (FStar.Pervasives.Native.Some (x, 1.0R)) ==>
;         p pure_result) ==>
;     (forall (b: FStar.Pervasives.Native.option (a & PulseCore.FractionalPermission.perm)).
;         FStar.Pervasives.Native.Some (x, 1.0R) == b ==>
;         FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac b FStar.Pervasives.Native.None /\
;         (forall (pure_result: Prims.unit).
;             FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac b FStar.Pervasives.Native.None ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full_values_compatible’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.PCM.Fraction.fst(66,8-66,63); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
              (or
               label_2
               ;; def=Pulse.Lib.PCM.Fraction.fst(66,8-66,63); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
               (Valid
                ;; def=Pulse.Lib.PCM.Fraction.fst(66,8-66,63); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
                (FStar.PCM.compatible
                 a
                 (Pulse.Lib.PCM.Fraction.fractional a @x0)
                 (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
                 (FStar.Pervasives.Native.Some
                  a
                  (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   a
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   @x1
                   (BoxReal 1.0)))
                 (FStar.Pervasives.Native.Some
                  a
                  (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
                  (FStar.Pervasives.Native.Mktuple2
                   a
                   U_zero
                   @x0
                   PulseCore.FractionalPermission.perm
                   @x1
                   (BoxReal 1.0)))))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Fraction.fst(67,1-68,47)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType
              @x3
              (FStar.Pervasives.Native.option
               a
               (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)))
             ;; def=Pulse.Lib.PCM.Fraction.fst(67,6-67,24); use=Pulse.Lib.PCM.Fraction.fst(67,6-67,24)
             (=
              (FStar.Pervasives.Native.Some
               a
               (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
               (FStar.Pervasives.Native.Mktuple2
                a
                U_zero
                @x0
                PulseCore.FractionalPermission.perm
                @x1
                (BoxReal 1.0)))
              @x3))
            ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
            (and
             ;; def=Pulse.Lib.PCM.Fraction.fst(68,9-68,47); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
             (or
              label_3
              ;; def=Pulse.Lib.PCM.Fraction.fst(68,9-68,47); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
              (Valid
               ;; def=Pulse.Lib.PCM.Fraction.fst(68,9-68,47); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
               (FStar.PCM.composable
                a
                (Pulse.Lib.PCM.Fraction.fractional a @x0)
                (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
                @x3
                (FStar.Pervasives.Native.None
                 a
                 (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)))))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=Pulse.Lib.PCM.Fraction.fst(68,9-68,47); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
                 (Valid
                  ;; def=Pulse.Lib.PCM.Fraction.fst(68,9-68,47); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
                  (FStar.PCM.composable
                   a
                   (Pulse.Lib.PCM.Fraction.fractional a @x0)
                   (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
                   @x3
                   (FStar.Pervasives.Native.None
                    a
                    (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Fraction.fst(68,2-68,8)
                 (ApplyTT @x2 @x4)))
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

; QUERY ID: (Pulse.Lib.PCM.Fraction.full_values_compatible, 1)
; STATUS: unsat
