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
(set-option :smt.arith.nl false)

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
(declare-fun FStar.Range.range (Dummy_sort) Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.SKIP () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.SKIP@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.Stop () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.Stop@base () Term)
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
; _: 'a -> FStar.Pervasives.Native.option 'b
(declare-fun Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d (Term Universe Term Universe) Term)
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
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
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
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.NotAListLiteral; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral)
   (= FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.NotAListLiteral))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.SKIP; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP)
   (= FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.SKIP))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.Stop; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop)
   (= FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.Stop))
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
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
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
  :named non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
  :named non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
  :named non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.MApply.termable; Namespace FStar.Tactics.MApply; Name FStar.Tactics.MApply.Mktermable; Namespace FStar.Tactics.MApply
(assert
 (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
  :named non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
  :named non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.lift_div_tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
    (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp @u0 @x1)))
       (HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
  :named non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___103 () Universe)
; universe local constant
(declare-fun uu___104 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: FStar.Pervasives.Native.option 'a)
;   (g: (_: 'a -> FStar.Pervasives.Native.option 'b)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;     (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(None? f) /\ ~(Some? f) ==> Prims.l_False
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
       (HasType @x0 (Tm_type uu___103))
       (HasType @x1 (Tm_type uu___104))
       (HasType @x2 (FStar.Pervasives.Native.option uu___103 @x0))
       (HasType @x3 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 uu___104 @x1 uu___103)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post uu___104 (FStar.Pervasives.Native.option uu___104 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(23,2-25,17)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(23,2-25,17)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(23,2-25,17)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2))
          ;; def=Pulse.Common.fst(22,12-22,13); use=Pulse.Common.fst(23,8-23,9)
          (not
           ;; def=Pulse.Common.fst(22,12-22,13); use=Pulse.Common.fst(23,8-23,9)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___103 @x0 @x2)))
          ;; def=Pulse.Common.fst(22,12-22,13); use=Pulse.Common.fst(23,8-23,9)
          (not
           ;; def=Pulse.Common.fst(22,12-22,13); use=Pulse.Common.fst(23,8-23,9)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___103 @x0 @x2))))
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

; QUERY ID: (Pulse.Common.op_let_Question, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
(declare-fun uu___458 () Universe)
; universe local constant
(declare-fun uu___457 () Universe)
; 'a : Type (Type)
(declare-fun x_079cb1cd226e21ac04a730b512ed1cd5_2 () Term)
; binder_x_079cb1cd226e21ac04a730b512ed1cd5_2
;;; Fact-ids: 
(assert
 (! (HasType x_079cb1cd226e21ac04a730b512ed1cd5_2 (Tm_type uu___458))
  :named binder_x_079cb1cd226e21ac04a730b512ed1cd5_2))
; 'b : Type (Type)
(declare-fun x_f869cbe7e7e71a765d0f1a5159faa09d_3 () Term)
; binder_x_f869cbe7e7e71a765d0f1a5159faa09d_3
;;; Fact-ids: 
(assert
 (! (HasType x_f869cbe7e7e71a765d0f1a5159faa09d_3 (Tm_type uu___457))
  :named binder_x_f869cbe7e7e71a765d0f1a5159faa09d_3))
; top : 'a ('a)
(declare-fun x_27ff3180e0593d20d16ed758f80579fc_4 () Term)
; binder_x_27ff3180e0593d20d16ed758f80579fc_4
;;; Fact-ids: 
(assert
 (! (HasType x_27ff3180e0593d20d16ed758f80579fc_4 x_079cb1cd226e21ac04a730b512ed1cd5_2)
  :named binder_x_27ff3180e0593d20d16ed758f80579fc_4))
; l : l: Prims.list 'b {l << top} (l: Prims.list 'b {l << top})
(declare-fun x_f03e7c37a82b11c275c58aca10696846_5 () Term)
(declare-fun Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f))
  :named refinement_kinding_Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_f869cbe7e7e71a765d0f1a5159faa09d_3))
      ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(39,42-39,50)
      (Valid
       ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(39,42-39,50)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
        x_079cb1cd226e21ac04a730b512ed1cd5_2
        @x1
        x_27ff3180e0593d20d16ed758f80579fc_4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f))
  :named refinement_interpretation_Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f))
; haseq for Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_f869cbe7e7e71a765d0f1a5159faa09d_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u0 @u1))))
    :qid haseqTm_refine_558b173dd9f5e8d6663f5b785db5fb4f))
  :named haseqTm_refine_558b173dd9f5e8d6663f5b785db5fb4f))
; binder_x_f03e7c37a82b11c275c58aca10696846_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_f03e7c37a82b11c275c58aca10696846_5
   (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f uu___457 uu___458))
  :named binder_x_f03e7c37a82b11c275c58aca10696846_5))
; f : x: 'b{x << l} -> Prims.bool (x: 'b{x << l} -> Prims.bool)
(declare-fun x_bb45ef295b55e23cce2bda618bb6b462_6 () Term)

(declare-fun Tm_refine_3e0434054ddd4813573df10aac9027c3 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3e0434054ddd4813573df10aac9027c3))
  :named refinement_kinding_Tm_refine_3e0434054ddd4813573df10aac9027c3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
      ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(39,64-39,70)
      (Valid
       ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(39,64-39,70)
       (Prims.precedes
        @u2
        @u2
        x_f869cbe7e7e71a765d0f1a5159faa09d_3
        (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f @u2 @u3)
        @x1
        x_f03e7c37a82b11c275c58aca10696846_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_3e0434054ddd4813573df10aac9027c3))
  :named refinement_interpretation_Tm_refine_3e0434054ddd4813573df10aac9027c3))
; haseq for Tm_refine_3e0434054ddd4813573df10aac9027c3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_f869cbe7e7e71a765d0f1a5159faa09d_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u0 @u1))))
    :qid haseqTm_refine_3e0434054ddd4813573df10aac9027c3))
  :named haseqTm_refine_3e0434054ddd4813573df10aac9027c3))
; x: 'b{x << l} -> bool
(declare-fun Tm_arrow_5004e3b0e12c818545bfeba6903b6058 (Universe Universe) Term)
; kinding_Tm_arrow_5004e3b0e12c818545bfeba6903b6058
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 @u0 @u1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_5004e3b0e12c818545bfeba6903b6058))
  :named kinding_Tm_arrow_5004e3b0e12c818545bfeba6903b6058))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_5004e3b0e12c818545bfeba6903b6058))
  :named Pulse.Common_pre_typing_Tm_arrow_5004e3b0e12c818545bfeba6903b6058))
; interpretation_Tm_arrow_5004e3b0e12c818545bfeba6903b6058
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_3e0434054ddd4813573df10aac9027c3 @u1 @u2))
         (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_5004e3b0e12c818545bfeba6903b6058.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_5004e3b0e12c818545bfeba6903b6058))
  :named Pulse.Common_interpretation_Tm_arrow_5004e3b0e12c818545bfeba6903b6058))
; binder_x_bb45ef295b55e23cce2bda618bb6b462_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_bb45ef295b55e23cce2bda618bb6b462_6
   (Tm_arrow_5004e3b0e12c818545bfeba6903b6058 uu___457 uu___458))
  :named binder_x_bb45ef295b55e23cce2bda618bb6b462_6))
(declare-fun Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
  :named refinement_kinding_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(39,42-39,50)
      (Valid
       ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(39,42-39,50)
       (Prims.precedes @u2 @u3 (Prims.list @u2 @x4) @x5 @x1 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
  :named refinement_interpretation_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
; haseq for Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3a2e61741a4439424919f4ad5c7e64d8))
  :named haseqTm_refine_3a2e61741a4439424919f4ad5c7e64d8))

(declare-fun Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
  :named refinement_kinding_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(39,64-39,70)
      (Valid
       ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(39,64-39,70)
       (Prims.precedes
        @u2
        @u2
        @x4
        (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u3 @x4 @x5 @x6)
        @x1
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
  :named refinement_interpretation_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
; haseq for Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
  :named haseqTm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
; x: 'b{x << l} -> bool
(declare-fun Tm_arrow_9010774079dbb91a4f08b487ccd14a86 (Universe Universe Term Term Term Term) Term)
; kinding_Tm_arrow_9010774079dbb91a4f08b487ccd14a86
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid kinding_Tm_arrow_9010774079dbb91a4f08b487ccd14a86))
  :named kinding_Tm_arrow_9010774079dbb91a4f08b487ccd14a86))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u2 @u3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Common_pre_typing_Tm_arrow_9010774079dbb91a4f08b487ccd14a86))
  :named Pulse.Common_pre_typing_Tm_arrow_9010774079dbb91a4f08b487ccd14a86))
; interpretation_Tm_arrow_9010774079dbb91a4f08b487ccd14a86
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u1 @u2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Common.fst(39,59-39,79); use=Pulse.Common.fst(39,59-39,79)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u1 @u2 @x3 @x4 @x5 @x6))
         (HasType (ApplyTT @x0 @x7) Prims.bool))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Common_interpretation_Tm_arrow_9010774079dbb91a4f08b487ccd14a86.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u1 @u2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Common_interpretation_Tm_arrow_9010774079dbb91a4f08b487ccd14a86))
  :named Pulse.Common_interpretation_Tm_arrow_9010774079dbb91a4f08b487ccd14a86))
(declare-fun Tm_refine_98552993d41e745c40461f8765f129e7 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_98552993d41e745c40461f8765f129e7 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_98552993d41e745c40461f8765f129e7 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_98552993d41e745c40461f8765f129e7))
  :named refinement_kinding_Tm_refine_98552993d41e745c40461f8765f129e7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98552993d41e745c40461f8765f129e7 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u2 @u3 @x6 @x4 @x5 @x7))
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      (or
       ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(40,2-42,40)
       (Valid
        ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(40,2-42,40)
        (Prims.precedes
         @u3
         @u3
         @x4
         x_079cb1cd226e21ac04a730b512ed1cd5_2
         @x5
         x_27ff3180e0593d20d16ed758f80579fc_4))
       ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
       (and
        ;; def=Pulse.Common.fst(39,21-39,24); use=Pulse.Common.fst(39,21-39,24)
        (Valid
         ;; def=Pulse.Common.fst(39,21-39,24); use=Pulse.Common.fst(39,21-39,24)
         (Prims.op_Equals_Equals_Equals
          @u3
          @x4
          x_079cb1cd226e21ac04a730b512ed1cd5_2
          @x5
          x_27ff3180e0593d20d16ed758f80579fc_4))
        ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(40,2-42,40)
        (Valid
         ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(40,2-42,40)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x6)
          (Prims.list @u2 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
          @x7
          x_f03e7c37a82b11c275c58aca10696846_5))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98552993d41e745c40461f8765f129e7 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98552993d41e745c40461f8765f129e7))
  :named refinement_interpretation_Tm_refine_98552993d41e745c40461f8765f129e7))
; haseq for Tm_refine_98552993d41e745c40461f8765f129e7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_98552993d41e745c40461f8765f129e7 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_9010774079dbb91a4f08b487ccd14a86 @u0 @u1 @x4 @x2 @x3 @x5))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_98552993d41e745c40461f8765f129e7 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98552993d41e745c40461f8765f129e7))
  :named haseqTm_refine_98552993d41e745c40461f8765f129e7))
(declare-fun Pulse.Common.for_all_dec (Universe Universe Term Term Term Term Term) Term)





; top: 'a -> l: list 'b {l << top} -> f: (x: 'b{x << l} -> bool){top << top \/ top === top /\ l << l}   -> bool
(declare-fun Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 (Universe Universe) Term)
; kinding_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51))
  :named kinding_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51))
  :named Pulse.Common_pre_typing_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51))
; interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 @x3)
          (HasType @x6 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u1 @x4 @x3 @x5))
          (HasType @x7 (Tm_refine_98552993d41e745c40461f8765f129e7 @u2 @u1 @x3 @x5 @x4 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
          Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51.1))
      (IsTotFun @x0)
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51.2))
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51.3))
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)) (HasType @x5 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51.4))
      ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(39,21-42,40)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 @x3)
          (HasType @x6 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u1 @x4 @x3 @x5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51))
  :named Pulse.Common_interpretation_Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51))
(declare-fun Pulse.Common.for_all_dec@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,8-39,19); use=Pulse.Common.fst(39,8-39,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Common.fst(39,8-39,19); use=Pulse.Common.fst(39,8-39,19)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.for_all_dec@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (Pulse.Common.for_all_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.for_all_dec@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((Pulse.Common.for_all_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_Pulse.Common.for_all_dec.1))
    :pattern ((Pulse.Common.for_all_dec@tok @u0 @u1))
    :qid token_correspondence_Pulse.Common.for_all_dec))
  :named token_correspondence_Pulse.Common.for_all_dec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,8-39,19); use=Pulse.Common.fst(39,8-39,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Common.for_all_dec@tok @u0 @u1)
     (Tm_arrow_54a04e3b1847ea6f31c73b265dee6d51 @u0 @u1))
    :pattern ((Pulse.Common.for_all_dec@tok @u0 @u1))
    :qid function_token_typing_Pulse.Common.for_all_dec))
  :named function_token_typing_Pulse.Common.for_all_dec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(39,8-39,19); use=Pulse.Common.fst(39,8-39,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 @x2)
      (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u1 @u0 @x3 @x2 @x4))
      (HasType @x6 (Tm_refine_98552993d41e745c40461f8765f129e7 @u1 @u0 @x2 @x4 @x3 @x5)))
     (HasType (Pulse.Common.for_all_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6) Prims.bool))
    :pattern ((Pulse.Common.for_all_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Common.for_all_dec))
  :named typing_Pulse.Common.for_all_dec))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'b) (b: Prims.list 'b).
;         l == b :: b ==>
;         b << l /\
;         (f b ==>
;           b << top /\
;           (forall (any_result: Prims.list 'b).
;               b == any_result ==> (forall (x: 'b). x << b ==> x << l) /\ (top << top \/ b << l)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_all_dec’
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
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(40,2-42,40)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(40,2-42,40)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(40,2-42,40)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(40,2-42,40)
      (and
       (implies
        ;; def=Pulse.Common.fst(39,30-39,31); use=Pulse.Common.fst(40,8-40,9)
        (and
         ;; def=Pulse.Common.fst(39,30-39,31); use=Pulse.Common.fst(40,8-40,9)
         (not
          ;; def=Pulse.Common.fst(39,30-39,31); use=Pulse.Common.fst(40,8-40,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___457
            x_f869cbe7e7e71a765d0f1a5159faa09d_3
            x_f03e7c37a82b11c275c58aca10696846_5)))
         ;; def=Pulse.Common.fst(39,30-39,31); use=Pulse.Common.fst(40,8-40,9)
         (not
          ;; def=Pulse.Common.fst(39,30-39,31); use=Pulse.Common.fst(40,8-40,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___457
            x_f869cbe7e7e71a765d0f1a5159faa09d_3
            x_f03e7c37a82b11c275c58aca10696846_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(40,2-42,40)
        (not
         ;; def=Pulse.Common.fst(39,30-39,31); use=Pulse.Common.fst(40,8-40,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___457
           x_f869cbe7e7e71a765d0f1a5159faa09d_3
           x_f03e7c37a82b11c275c58aca10696846_5)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(40,2-42,40)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(40,2-42,40)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___457 x_f869cbe7e7e71a765d0f1a5159faa09d_3))
               ;; def=Pulse.Common.fst(39,30-42,9); use=Pulse.Common.fst(40,8-42,9)
               (=
                x_f03e7c37a82b11c275c58aca10696846_5
                (Prims.Cons uu___457 x_f869cbe7e7e71a765d0f1a5159faa09d_3 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(42,13-42,40)
              (and
               ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,15-42,16)
               (or
                label_2
                ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,15-42,16)
                (Valid
                 ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,15-42,16)
                 (Prims.precedes
                  uu___457
                  uu___457
                  x_f869cbe7e7e71a765d0f1a5159faa09d_3
                  (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f uu___457 uu___458)
                  @x1
                  x_f03e7c37a82b11c275c58aca10696846_5)))
               (implies
                ;; def=Pulse.Common.fst(42,13-42,16); use=Pulse.Common.fst(42,13-42,16)
                (BoxBool_proj_0 (ApplyTT x_bb45ef295b55e23cce2bda618bb6b462_6 @x1))
                ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(42,13-42,40)
                (and
                 ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(42,36-42,38)
                 (or
                  label_3
                  ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(42,36-42,38)
                  (Valid
                   ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(42,36-42,38)
                   (Prims.precedes
                    uu___457
                    uu___458
                    (Prims.list uu___457 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
                    x_079cb1cd226e21ac04a730b512ed1cd5_2
                    @x2
                    x_27ff3180e0593d20d16ed758f80579fc_4)))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(42,13-42,40)
                 (forall ((@x3 Term))
                  (! (implies
                    (and
                     (HasType @x3 (Prims.list uu___457 x_f869cbe7e7e71a765d0f1a5159faa09d_3))
                     ;; def=Pulse.Common.fst(39,30-42,9); use=Pulse.Common.fst(42,13-42,40)
                     (= @x2 @x3))
                    ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(42,39-42,40)
                    (and
                     ;; def=Pulse.Common.fst(42,39-42,40); use=Pulse.Common.fst(42,39-42,40)
                     (forall ((@x4 Term))
                      (! (implies
                        (and
                         (HasType @x4 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
                         ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,39-42,40)
                         (Valid
                          ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,39-42,40)
                          (Prims.precedes
                           uu___457
                           uu___457
                           x_f869cbe7e7e71a765d0f1a5159faa09d_3
                           (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f uu___457 uu___458)
                           @x4
                           @x2)))
                        ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,39-42,40)
                        (or
                         label_4
                         ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,39-42,40)
                         (Valid
                          ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(42,39-42,40)
                          (Prims.precedes
                           uu___457
                           uu___457
                           x_f869cbe7e7e71a765d0f1a5159faa09d_3
                           (Tm_refine_558b173dd9f5e8d6663f5b785db5fb4f uu___457 uu___458)
                           @x4
                           x_f03e7c37a82b11c275c58aca10696846_5))))
                       :qid @query.5))
                     ;; def=Pulse.Common.fst(39,21-42,40); use=Pulse.Common.fst(42,39-42,40)
                     (or
                      label_5
                      ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(42,39-42,40)
                      (Valid
                       ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(42,39-42,40)
                       (Prims.precedes
                        uu___458
                        uu___458
                        x_079cb1cd226e21ac04a730b512ed1cd5_2
                        x_079cb1cd226e21ac04a730b512ed1cd5_2
                        x_27ff3180e0593d20d16ed758f80579fc_4
                        x_27ff3180e0593d20d16ed758f80579fc_4))
                      ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(42,39-42,40)
                      (Valid
                       ;; def=Pulse.Common.fst(40,2-42,40); use=Pulse.Common.fst(42,39-42,40)
                       (Prims.precedes
                        uu___457
                        uu___457
                        (Prims.list uu___457 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
                        (Prims.list uu___457 x_f869cbe7e7e71a765d0f1a5159faa09d_3)
                        @x2
                        x_f03e7c37a82b11c275c58aca10696846_5)))))
                   :qid @query.4))))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.for_all_dec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d (Universe Universe Term Term Term Term) Term)
; haseq for Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
;;; Fact-ids: Name Pulse.Common.for_all_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3a2e61741a4439424919f4ad5c7e64d8))
  :named haseqTm_refine_3a2e61741a4439424919f4ad5c7e64d8))
; haseq for Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d
;;; Fact-ids: Name Pulse.Common.for_all_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
  :named haseqTm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Common.for_all_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(39,42-39,50)
      (Valid
       ;; def=Pulse.Common.fst(39,42-39,50); use=Pulse.Common.fst(39,42-39,50)
       (Prims.precedes @u2 @u3 (Prims.list @u2 @x4) @x5 @x1 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
  :named refinement_interpretation_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Common.for_all_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(39,64-39,70)
      (Valid
       ;; def=Pulse.Common.fst(39,64-39,70); use=Pulse.Common.fst(39,64-39,70)
       (Prims.precedes
        @u2
        @u2
        @x4
        (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u3 @x4 @x5 @x6)
        @x1
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
  :named refinement_interpretation_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
; refinement kinding
;;; Fact-ids: Name Pulse.Common.for_all_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(39,29-39,52); use=Pulse.Common.fst(39,29-39,52)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
  :named refinement_kinding_Tm_refine_3a2e61741a4439424919f4ad5c7e64d8))
; refinement kinding
;;; Fact-ids: Name Pulse.Common.for_all_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(39,59-39,71); use=Pulse.Common.fst(39,59-39,71)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
  :named refinement_kinding_Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d))
(push) ;; push{1
; universe local constant
(declare-fun uu___535 () Universe)
; universe local constant
(declare-fun uu___534 () Universe)
; universe local constant
(declare-fun uu___533 () Universe)
; 'a : Type (Type)
(declare-fun x_1f4c386c3dc4ab43ed88e3422f5eee2f_3 () Term)
; binder_x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
;;; Fact-ids: 
(assert
 (! (HasType x_1f4c386c3dc4ab43ed88e3422f5eee2f_3 (Tm_type uu___535))
  :named binder_x_1f4c386c3dc4ab43ed88e3422f5eee2f_3))
; 'b : Type (Type)
(declare-fun x_c26779fe69b74e46670b36dcf5bec4f5_4 () Term)
; binder_x_c26779fe69b74e46670b36dcf5bec4f5_4
;;; Fact-ids: 
(assert
 (! (HasType x_c26779fe69b74e46670b36dcf5bec4f5_4 (Tm_type uu___534))
  :named binder_x_c26779fe69b74e46670b36dcf5bec4f5_4))
; 'c : Type (Type)
(declare-fun x_129454ad854b148f047ee24d2c9e207e_5 () Term)
; binder_x_129454ad854b148f047ee24d2c9e207e_5
;;; Fact-ids: 
(assert
 (! (HasType x_129454ad854b148f047ee24d2c9e207e_5 (Tm_type uu___533))
  :named binder_x_129454ad854b148f047ee24d2c9e207e_5))
; top : 'a ('a)
(declare-fun x_9d6ea9bfb3fffe4904cf97abb9e4042d_6 () Term)
; binder_x_9d6ea9bfb3fffe4904cf97abb9e4042d_6
;;; Fact-ids: 
(assert
 (! (HasType x_9d6ea9bfb3fffe4904cf97abb9e4042d_6 x_1f4c386c3dc4ab43ed88e3422f5eee2f_3)
  :named binder_x_9d6ea9bfb3fffe4904cf97abb9e4042d_6))
; l : l: Prims.list 'b {l << top} (l: Prims.list 'b {l << top})
(declare-fun x_b3f10f77841ec986ff841f0b252ace4d_7 () Term)
(declare-fun Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,25-44,48); use=Pulse.Common.fst(44,25-44,48)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf))
  :named refinement_kinding_Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,25-44,48); use=Pulse.Common.fst(44,25-44,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_c26779fe69b74e46670b36dcf5bec4f5_4))
      ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(44,38-44,46)
      (Valid
       ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(44,38-44,46)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_c26779fe69b74e46670b36dcf5bec4f5_4)
        x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
        @x1
        x_9d6ea9bfb3fffe4904cf97abb9e4042d_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf))
  :named refinement_interpretation_Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf))
; haseq for Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,25-44,48); use=Pulse.Common.fst(44,25-44,48)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_c26779fe69b74e46670b36dcf5bec4f5_4))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u0 @u1))))
    :qid haseqTm_refine_d887a72d2f8e1065fe2b1e6062bb86bf))
  :named haseqTm_refine_d887a72d2f8e1065fe2b1e6062bb86bf))
; binder_x_b3f10f77841ec986ff841f0b252ace4d_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_b3f10f77841ec986ff841f0b252ace4d_7
   (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf uu___534 uu___535))
  :named binder_x_b3f10f77841ec986ff841f0b252ace4d_7))
; f : x: 'b{x << l} -> 'c (x: 'b{x << l} -> 'c)
(declare-fun x_46f0dad96904bb8653ae0ccadb46ed31_8 () Term)

(declare-fun Tm_refine_d4141de34b83e37087e4b23298612d29 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,67); use=Pulse.Common.fst(44,55-44,67)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_d4141de34b83e37087e4b23298612d29 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d4141de34b83e37087e4b23298612d29 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d4141de34b83e37087e4b23298612d29))
  :named refinement_kinding_Tm_refine_d4141de34b83e37087e4b23298612d29))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,67); use=Pulse.Common.fst(44,55-44,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d4141de34b83e37087e4b23298612d29 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_c26779fe69b74e46670b36dcf5bec4f5_4)
      ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(44,60-44,66)
      (Valid
       ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(44,60-44,66)
       (Prims.precedes
        @u2
        @u2
        x_c26779fe69b74e46670b36dcf5bec4f5_4
        (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf @u2 @u3)
        @x1
        x_b3f10f77841ec986ff841f0b252ace4d_7))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d4141de34b83e37087e4b23298612d29 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_d4141de34b83e37087e4b23298612d29))
  :named refinement_interpretation_Tm_refine_d4141de34b83e37087e4b23298612d29))
; haseq for Tm_refine_d4141de34b83e37087e4b23298612d29
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,67); use=Pulse.Common.fst(44,55-44,67)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d4141de34b83e37087e4b23298612d29 @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_c26779fe69b74e46670b36dcf5bec4f5_4)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d4141de34b83e37087e4b23298612d29 @u0 @u1))))
    :qid haseqTm_refine_d4141de34b83e37087e4b23298612d29))
  :named haseqTm_refine_d4141de34b83e37087e4b23298612d29))
; x: 'b{x << l} -> 'c
(declare-fun Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 (Universe Universe Universe) Term)
; kinding_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98))
  :named kinding_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98))
  :named Pulse.Common_pre_typing_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98))
; interpretation_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_d4141de34b83e37087e4b23298612d29 @u1 @u2))
         (HasType (ApplyTT @x0 @x4) x_129454ad854b148f047ee24d2c9e207e_5))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98))
  :named Pulse.Common_interpretation_Tm_arrow_5efb9075d1430778fcd1f42a5a385d98))
; binder_x_46f0dad96904bb8653ae0ccadb46ed31_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_46f0dad96904bb8653ae0ccadb46ed31_8
   (Tm_arrow_5efb9075d1430778fcd1f42a5a385d98 uu___534 uu___535 uu___533))
  :named binder_x_46f0dad96904bb8653ae0ccadb46ed31_8))



; x: 'b{x << l} -> 'c
(declare-fun
 Tm_arrow_83c6adbd38688e5fe14370e0065f222d
 (Universe Universe Term Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_83c6adbd38688e5fe14370e0065f222d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max @u7 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max @u7 @u0))))
    :qid kinding_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
  :named kinding_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u2 @u3 @x4 @x5 @x6 @x7 @x8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u2 @u3 @x4 @x5 @x6 @x7 @x8 @u9)))
    :qid Pulse.Common_pre_typing_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
  :named Pulse.Common_pre_typing_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
; interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u1 @u2 @x3 @x4 @x5 @x6))
         (HasType (ApplyTT @x0 @x9) @x7))
        :pattern ((ApplyTT @x0 @x9))
        :qid Pulse.Common_interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid Pulse.Common_interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
  :named Pulse.Common_interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
(declare-fun
 Tm_refine_805292477fb2d714917ecb1648e14503
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_refine_805292477fb2d714917ecb1648e14503 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType
       (Tm_refine_805292477fb2d714917ecb1648e14503 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max @u2 @u0))))
    :qid refinement_kinding_Tm_refine_805292477fb2d714917ecb1648e14503))
  :named refinement_kinding_Tm_refine_805292477fb2d714917ecb1648e14503))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_805292477fb2d714917ecb1648e14503 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u2 @u3 @x7 @x5 @x6 @x8 @x9 @u4))
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (or
       ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(45,2-47,36)
       (Valid
        ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(45,2-47,36)
        (Prims.precedes
         @u3
         @u3
         @x5
         x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
         @x6
         x_9d6ea9bfb3fffe4904cf97abb9e4042d_6))
       ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
       (and
        ;; def=Pulse.Common.fst(44,17-44,20); use=Pulse.Common.fst(44,17-44,20)
        (Valid
         ;; def=Pulse.Common.fst(44,17-44,20); use=Pulse.Common.fst(44,17-44,20)
         (Prims.op_Equals_Equals_Equals
          @u3
          @x5
          x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
          @x6
          x_9d6ea9bfb3fffe4904cf97abb9e4042d_6))
        ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(45,2-47,36)
        (Valid
         ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(45,2-47,36)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x7)
          (Prims.list @u2 x_c26779fe69b74e46670b36dcf5bec4f5_4)
          @x8
          x_b3f10f77841ec986ff841f0b252ace4d_7))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_805292477fb2d714917ecb1648e14503 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_805292477fb2d714917ecb1648e14503))
  :named refinement_interpretation_Tm_refine_805292477fb2d714917ecb1648e14503))
; haseq for Tm_refine_805292477fb2d714917ecb1648e14503
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u2 @u0)
       (Tm_refine_805292477fb2d714917ecb1648e14503 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
     (Valid
      (Prims.hasEq
       (U_max @u2 @u0)
       (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u0 @u1 @x5 @x3 @x4 @x6 @x7 @u2))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u2 @u0)
        (Tm_refine_805292477fb2d714917ecb1648e14503 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_805292477fb2d714917ecb1648e14503))
  :named haseqTm_refine_805292477fb2d714917ecb1648e14503))
(declare-fun Pulse.Common.map_dec (Universe Universe Universe Term Term Term Term Term Term) Term)





; top: 'a -> l: list 'b {l << top} -> f: (x: 'b{x << l} -> 'c){top << top \/ top === top /\ l << l}   -> list 'c
(declare-fun Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 (Universe Universe Universe) Term)
; kinding_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77))
  :named kinding_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77))
  :named Pulse.Common_pre_typing_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77))
; interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 @x4)
          (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u1 @x5 @x4 @x7))
          (HasType @x9 (Tm_refine_805292477fb2d714917ecb1648e14503 @u2 @u1 @u3 @x4 @x7 @x5 @x8 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9)
          (Prims.list @u3 @x6)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9))
        :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77.1))
      (IsTotFun @x0)
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77.2))
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77.3))
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77.4))
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 @x4))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77.5))
      ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(44,17-47,36)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 @x4)
          (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u1 @x5 @x4 @x7)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77))
  :named Pulse.Common_interpretation_Tm_arrow_1e07a0da18766dc6a6f1760e36faac77))
(declare-fun Pulse.Common.map_dec@tok (Universe Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.map_dec@tok @u0 @u1 @u2) @x3) @x4) @x5)
          @x6)
         @x7)
        @x8)
       (Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.map_dec@tok @u0 @u1 @u2) @x3) @x4) @x5)
           @x6)
          @x7)
         @x8))
      :pattern ((Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_Pulse.Common.map_dec.1))
    :pattern ((Pulse.Common.map_dec@tok @u0 @u1 @u2))
    :qid token_correspondence_Pulse.Common.map_dec))
  :named token_correspondence_Pulse.Common.map_dec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Pulse.Common.map_dec@tok @u0 @u1 @u2)
     (Tm_arrow_1e07a0da18766dc6a6f1760e36faac77 @u0 @u1 @u2))
    :pattern ((Pulse.Common.map_dec@tok @u0 @u1 @u2))
    :qid function_token_typing_Pulse.Common.map_dec))
  :named function_token_typing_Pulse.Common.map_dec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x3)
      (HasType @x7 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u1 @u0 @x4 @x3 @x6))
      (HasType @x8 (Tm_refine_805292477fb2d714917ecb1648e14503 @u1 @u0 @u2 @x3 @x6 @x4 @x7 @x5)))
     (HasType (Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8) (Prims.list @u2 @x5)))
    :pattern ((Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Common.map_dec))
  :named typing_Pulse.Common.map_dec))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'c)).
;   (forall (x: Prims.list 'c). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'b) (b: Prims.list 'b).
;         l == b :: b ==>
;         b << l /\
;         (forall (any_result: 'b).
;             b == any_result ==>
;             (forall (any_result: 'c).
;                 f b == any_result ==>
;                 b << top /\
;                 (forall (any_result: Prims.list 'b).
;                     b == any_result ==>
;                     (forall (x: 'b). x << b ==> x << l) /\ (top << top \/ b << l))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map_dec’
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
        (Prims.pure_post uu___533 (Prims.list uu___533 x_129454ad854b148f047ee24d2c9e207e_5)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(45,2-47,36)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(45,2-47,36)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(45,2-47,36)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(45,2-47,36)
      (and
       (implies
        ;; def=Pulse.Common.fst(44,26-44,27); use=Pulse.Common.fst(45,8-45,9)
        (and
         ;; def=Pulse.Common.fst(44,26-44,27); use=Pulse.Common.fst(45,8-45,9)
         (not
          ;; def=Pulse.Common.fst(44,26-44,27); use=Pulse.Common.fst(45,8-45,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___534
            x_c26779fe69b74e46670b36dcf5bec4f5_4
            x_b3f10f77841ec986ff841f0b252ace4d_7)))
         ;; def=Pulse.Common.fst(44,26-44,27); use=Pulse.Common.fst(45,8-45,9)
         (not
          ;; def=Pulse.Common.fst(44,26-44,27); use=Pulse.Common.fst(45,8-45,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___534
            x_c26779fe69b74e46670b36dcf5bec4f5_4
            x_b3f10f77841ec986ff841f0b252ace4d_7))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(45,2-47,36)
        (not
         ;; def=Pulse.Common.fst(44,26-44,27); use=Pulse.Common.fst(45,8-45,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___534
           x_c26779fe69b74e46670b36dcf5bec4f5_4
           x_b3f10f77841ec986ff841f0b252ace4d_7)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(45,2-47,36)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_c26779fe69b74e46670b36dcf5bec4f5_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(45,2-47,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___534 x_c26779fe69b74e46670b36dcf5bec4f5_4))
               ;; def=Pulse.Common.fst(44,26-47,9); use=Pulse.Common.fst(45,8-47,9)
               (=
                x_b3f10f77841ec986ff841f0b252ace4d_7
                (Prims.Cons uu___534 x_c26779fe69b74e46670b36dcf5bec4f5_4 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(45,2-47,36)
              (and
               ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,15-47,16)
               (or
                label_2
                ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,15-47,16)
                (Valid
                 ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,15-47,16)
                 (Prims.precedes
                  uu___534
                  uu___534
                  x_c26779fe69b74e46670b36dcf5bec4f5_4
                  (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf uu___534 uu___535)
                  @x1
                  x_b3f10f77841ec986ff841f0b252ace4d_7)))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(45,2-47,36)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 x_c26779fe69b74e46670b36dcf5bec4f5_4)
                   ;; def=Pulse.Common.fst(44,55-47,5); use=Pulse.Common.fst(45,2-47,36)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(45,2-47,36)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_129454ad854b148f047ee24d2c9e207e_5)
                      ;; def=Prims.fst(578,11-578,13); use=Pulse.Common.fst(45,2-47,36)
                      (= (ApplyTT x_46f0dad96904bb8653ae0ccadb46ed31_8 @x1) @x4))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(45,2-47,36)
                     (and
                      ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(47,32-47,34)
                      (or
                       label_3
                       ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(47,32-47,34)
                       (Valid
                        ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(47,32-47,34)
                        (Prims.precedes
                         uu___534
                         uu___535
                         (Prims.list uu___534 x_c26779fe69b74e46670b36dcf5bec4f5_4)
                         x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
                         @x2
                         x_9d6ea9bfb3fffe4904cf97abb9e4042d_6)))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(45,2-47,36)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___534 x_c26779fe69b74e46670b36dcf5bec4f5_4))
                          ;; def=Pulse.Common.fst(44,26-47,9); use=Pulse.Common.fst(45,2-47,36)
                          (= @x2 @x5))
                         ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(47,35-47,36)
                         (and
                          ;; def=Pulse.Common.fst(47,35-47,36); use=Pulse.Common.fst(47,35-47,36)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 x_c26779fe69b74e46670b36dcf5bec4f5_4)
                              ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,35-47,36)
                              (Valid
                               ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,35-47,36)
                               (Prims.precedes
                                uu___534
                                uu___534
                                x_c26779fe69b74e46670b36dcf5bec4f5_4
                                (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf uu___534 uu___535)
                                @x6
                                @x2)))
                             ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,35-47,36)
                             (or
                              label_4
                              ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,35-47,36)
                              (Valid
                               ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(47,35-47,36)
                               (Prims.precedes
                                uu___534
                                uu___534
                                x_c26779fe69b74e46670b36dcf5bec4f5_4
                                (Tm_refine_d887a72d2f8e1065fe2b1e6062bb86bf uu___534 uu___535)
                                @x6
                                x_b3f10f77841ec986ff841f0b252ace4d_7))))
                            :qid @query.7))
                          ;; def=Pulse.Common.fst(44,17-47,36); use=Pulse.Common.fst(47,35-47,36)
                          (or
                           label_5
                           ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(47,35-47,36)
                           (Valid
                            ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(47,35-47,36)
                            (Prims.precedes
                             uu___535
                             uu___535
                             x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
                             x_1f4c386c3dc4ab43ed88e3422f5eee2f_3
                             x_9d6ea9bfb3fffe4904cf97abb9e4042d_6
                             x_9d6ea9bfb3fffe4904cf97abb9e4042d_6))
                           ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(47,35-47,36)
                           (Valid
                            ;; def=Pulse.Common.fst(45,2-47,36); use=Pulse.Common.fst(47,35-47,36)
                            (Prims.precedes
                             uu___534
                             uu___534
                             (Prims.list uu___534 x_c26779fe69b74e46670b36dcf5bec4f5_4)
                             (Prims.list uu___534 x_c26779fe69b74e46670b36dcf5bec4f5_4)
                             @x2
                             x_b3f10f77841ec986ff841f0b252ace4d_7)))))
                        :qid @query.6))))
                    :qid @query.5)))
                 :qid @query.4))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.map_dec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.int () Term)
(declare-fun Prims.min (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for Prims.min
;;; Fact-ids: Name Prims.min; Namespace Prims
(assert
 (! ;; def=Prims.fst(676,4-676,7); use=Prims.fst(676,4-676,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.min @x0 @x1)
     (let ((@lb2 (Prims.op_LessThanOrEqual @x0 @x1))) (ite (= @lb2 (BoxBool true)) @x0 @x1)))
    :pattern ((Prims.min @x0 @x1))
    :qid equation_Prims.min))
  :named equation_Prims.min))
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
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.min; Namespace Prims
(assert
 (! ;; def=Prims.fst(676,4-676,7); use=Prims.fst(676,4-676,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.min @x0 @x1) Prims.int))
    :pattern ((Prims.min @x0 @x1))
    :qid typing_Prims.min))
  :named typing_Prims.min))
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
(declare-fun uu___858 () Universe)
; universe local constant
(declare-fun uu___857 () Universe)
; universe local constant
(declare-fun uu___856 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Common.zipWith (Universe Universe Universe Term Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.zipWith@tok (Universe Universe Universe) Term)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5 (Term Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(49,21-49,39); use=Pulse.Common.fst(49,21-49,39)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=Pulse.Common.fst(49,21-49,39); use=Pulse.Common.fst(49,21-49,39)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
       (HasType
        (Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5 @x3 @x4 @x5)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5 @x3 @x4 @x5)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5))
  :named non_total_function_typing_Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5))
(declare-fun
 Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55))
  :named refinement_kinding_Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x5))
      ;; def=Pulse.Common.fst(50,22-50,66); use=Pulse.Common.fst(52,2-55,40)
      (=
       (FStar.List.Tot.Base.length @u2 @x5 @x1)
       (Prims.min (FStar.List.Tot.Base.length @u3 @x6 @x7) (FStar.List.Tot.Base.length @u4 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55))
  :named refinement_interpretation_Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55))
; haseq for Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_a8cb84a2f0f16f83bed2bc73fd826c55))
  :named haseqTm_refine_a8cb84a2f0f16f83bed2bc73fd826c55))
; _: l': list 'c {L.length l' == min (L.length l) (L.length m)} -> prop
(declare-fun
 Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid kinding_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f))
  :named kinding_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :qid Pulse.Common_pre_typing_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f))
  :named Pulse.Common_pre_typing_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f))
; interpretation_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      ;; def=Pulse.Common.fst(50,8-50,68); use=Pulse.Common.fst(52,2-55,40)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
         (HasType (ApplyTT @x0 @x9) Prims.prop))
        :pattern ((ApplyTT @x0 @x9))
        :qid Pulse.Common_interpretation_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Common_interpretation_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f))
  :named Pulse.Common_interpretation_Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f))


























; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   ('c: Type)
;   (f: (_: 'a -> _: 'b -> FStar.Tactics.Effect.Tac 'c))
;   (l: Prims.list 'a)
;   (m: Prims.list 'b).
;   (* - Could not prove post-condition *)
;   forall (p:
;     (
;           _:
;             l':
;             Prims.list 'c
;               { FStar.List.Tot.Base.length l' ==
;                 Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) }
;         -> Prims.prop)).
;     (forall (r:
;         l':
;         Prims.list 'c
;           { FStar.List.Tot.Base.length l' ==
;             Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) }).
;         p r) ==>
;     (forall (k:
;         (
;               _:
;                 l':
;                 Prims.list 'c
;                   { FStar.List.Tot.Base.length l' ==
;                     Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) }
;             -> Prims.prop)).
;         (forall (r:
;             l':
;             Prims.list 'c
;               { FStar.List.Tot.Base.length l' ==
;                 Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) }).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (k:
;             (
;                   _:
;                     l':
;                     Prims.list 'c
;                       { FStar.List.Tot.Base.length l' ==
;                         Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) }
;                 -> Prims.prop)).
;             (forall (r:
;                 l':
;                 Prims.list 'c
;                   { FStar.List.Tot.Base.length l' ==
;                     Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) }).
;                 {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             (Nil? (l, m)._1 && Nil? (l, m)._2 ==>
;               (l, m) == ([], []) ==>
;               FStar.List.Tot.Base.length [] ==
;               Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m)) /\
;             (~(Nil? (l, m)._1 && Nil? (l, m)._2) ==>
;               (forall (k:
;                   (
;                         _:
;                           l':
;                           Prims.list 'c
;                             { FStar.List.Tot.Base.length l' ==
;                               Prims.min (FStar.List.Tot.Base.length l)
;                                 (FStar.List.Tot.Base.length m) }
;                       -> Prims.prop)).
;                   (forall (r:
;                       l':
;                       Prims.list 'c
;                         { FStar.List.Tot.Base.length l' ==
;                           Prims.min (FStar.List.Tot.Base.length l) (FStar.List.Tot.Base.length m) })
;                     .
;                       {:pattern Prims.guard_free (k r)}
;                       k r) ==>
;                   Cons? (l, m)._1 && Cons? (l, m)._2 ==>
;                   (forall (x: 'a)
;                       (x: Prims.list 'a)
;                       (x: 'b)
;                       (x: Prims.list 'b)
;                       (k:
;                       (
;                             _:
;                               l':
;                               Prims.list 'c
;                                 { FStar.List.Tot.Base.length l' ==
;                                   Prims.min (FStar.List.Tot.Base.length l)
;                                     (FStar.List.Tot.Base.length m) }
;                           -> Prims.prop)).
;                       (forall (r:
;                           l':
;                           Prims.list 'c
;                             { FStar.List.Tot.Base.length l' ==
;                               Prims.min (FStar.List.Tot.Base.length l)
;                                 (FStar.List.Tot.Base.length m) }).
;                           {:pattern Prims.guard_free (k r)}
;                           k r) ==>
;                       (l, m) == (x :: x, x :: x) ==>
;                       (forall (k:
;                           (
;                                 _:
;                                   l':
;                                   Prims.list 'c
;                                     { FStar.List.Tot.Base.length l' ==
;                                       Prims.min (FStar.List.Tot.Base.length l)
;                                         (FStar.List.Tot.Base.length m) }
;                               -> Prims.prop)).
;                           (forall (r:
;                               l':
;                               Prims.list 'c
;                                 { FStar.List.Tot.Base.length l' ==
;                                   Prims.min (FStar.List.Tot.Base.length l)
;                                     (FStar.List.Tot.Base.length m) }).
;                               {:pattern Prims.guard_free (k r)}
;                               k r) ==>
;                           (forall (r: 'c)
;                               (k:
;                               (
;                                     _:
;                                       l':
;                                       Prims.list 'c
;                                         { FStar.List.Tot.Base.length l' ==
;                                           Prims.min (FStar.List.Tot.Base.length l)
;                                             (FStar.List.Tot.Base.length m) }
;                                   -> Prims.prop)).
;                               (forall (r:
;                                   l':
;                                   Prims.list 'c
;                                     { FStar.List.Tot.Base.length l' ==
;                                       Prims.min (FStar.List.Tot.Base.length l)
;                                         (FStar.List.Tot.Base.length m) }).
;                                   {:pattern Prims.guard_free (k r)}
;                                   k r) ==>
;                               (forall (k:
;                                   (
;                                         _:
;                                           l':
;                                           Prims.list 'c
;                                             { FStar.List.Tot.Base.length l' ==
;                                               Prims.min (FStar.List.Tot.Base.length x)
;                                                 (FStar.List.Tot.Base.length x) }
;                                       -> Prims.prop)).
;                                   (forall (r:
;                                       l':
;                                       Prims.list 'c
;                                         { FStar.List.Tot.Base.length l' ==
;                                           Prims.min (FStar.List.Tot.Base.length x)
;                                             (FStar.List.Tot.Base.length x) }).
;                                       {:pattern Prims.guard_free (k r)}
;                                       (forall (k:
;                                           (
;                                                 _:
;                                                   l':
;                                                   Prims.list 'c
;                                                     { FStar.List.Tot.Base.length l' ==
;                                                       Prims.min (FStar.List.Tot.Base.length l)
;                                                         (FStar.List.Tot.Base.length m) }
;                                               -> Prims.prop)).
;                                           (forall (r:
;                                               l':
;                                               Prims.list 'c
;                                                 { FStar.List.Tot.Base.length l' ==
;                                                   Prims.min (FStar.List.Tot.Base.length l)
;                                                     (FStar.List.Tot.Base.length m) }).
;                                               {:pattern Prims.guard_free (k r)}
;                                               k r) ==>
;                                           FStar.List.Tot.Base.length (r :: r) ==
;                                           Prims.min (FStar.List.Tot.Base.length l)
;                                             (FStar.List.Tot.Base.length m)) ==>
;                                       k r) ==>
;                                   (forall (r:
;                                       l':
;                                       Prims.list 'c
;                                         { FStar.List.Tot.Base.length l' ==
;                                           Prims.min (FStar.List.Tot.Base.length x)
;                                             (FStar.List.Tot.Base.length x) }).
;                                       k r)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec zipWith’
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
       (HasType @x0 (Tm_type uu___858))
       (HasType @x1 (Tm_type uu___857))
       (HasType @x2 (Tm_type uu___856))
       (HasType @x3 (Non_total_Tm_arrow_ca668ba3d5284fe4336ce39cc887baa5 @x0 @x1 @x2))
       (HasType @x4 (Prims.list uu___858 @x0))
       (HasType @x5 (Prims.list uu___857 @x1)))
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f uu___856 uu___858 uu___857 @x2 @x0 @x4 @x1 @x5))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Common.fst(52,2-55,40)
          (forall ((@x7 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x7
               (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55
                uu___856
                uu___858
                uu___857
                @x2
                @x0
                @x4
                @x1
                @x5)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Common.fst(52,2-55,40)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Common.fst(52,2-55,40)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Common.fst(52,2-55,40)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Common.fst(52,2-55,40)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType
              @x7
              (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
               uu___856
               uu___858
               uu___857
               @x2
               @x0
               @x4
               @x1
               @x5))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
             (forall ((@x8 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                (ApplyTT @x7 @x8))
               :pattern ((ApplyTT @x7 @x8))
               :qid @query.4)))
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                  uu___856
                  uu___858
                  uu___857
                  @x2
                  @x0
                  @x4
                  @x1
                  @x5))
                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
                (forall ((@x9 Term))
                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                  (Valid
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                   (ApplyTT @x8 @x9))
                  :pattern ((ApplyTT @x8 @x9))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=Pulse.Common.fst(52,2-55,40)
               (and
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(73,16-73,36); use=Pulse.Common.fst(52,2-55,40)
                 (and
                  (BoxBool_proj_0
                   (Prims.uu___is_Nil
                    uu___858
                    @x0
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                     uu___858
                     uu___857
                     (Prims.list uu___858 @x0)
                     (Prims.list uu___857 @x1)
                     (FStar.Pervasives.Native.Mktuple2
                      uu___858
                      uu___857
                      (Prims.list uu___858 @x0)
                      (Prims.list uu___857 @x1)
                      @x4
                      @x5))))
                  (BoxBool_proj_0
                   (Prims.uu___is_Nil
                    uu___857
                    @x1
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                     uu___858
                     uu___857
                     (Prims.list uu___858 @x0)
                     (Prims.list uu___857 @x1)
                     (FStar.Pervasives.Native.Mktuple2
                      uu___858
                      uu___857
                      (Prims.list uu___858 @x0)
                      (Prims.list uu___857 @x1)
                      @x4
                      @x5))))
                  ;; def=Pulse.Common.fst(52,8-53,10); use=Pulse.Common.fst(52,8-53,10)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    uu___858
                    uu___857
                    (Prims.list uu___858 @x0)
                    (Prims.list uu___857 @x1)
                    @x4
                    @x5)
                   (FStar.Pervasives.Native.Mktuple2
                    uu___858
                    uu___857
                    (Prims.list uu___858 @x0)
                    (Prims.list uu___857 @x1)
                    (Prims.Nil uu___858 @x0)
                    (Prims.Nil uu___857 @x1))))
                 ;; def=Pulse.Common.fst(50,22-50,66); use=Pulse.Common.fst(53,14-53,16)
                 (or
                  label_2
                  ;; def=Pulse.Common.fst(50,22-50,66); use=Pulse.Common.fst(53,14-53,16)
                  (=
                   (FStar.List.Tot.Base.length uu___856 @x2 (Prims.Nil uu___856 @x2))
                   (Prims.min
                    (FStar.List.Tot.Base.length uu___858 @x0 @x4)
                    (FStar.List.Tot.Base.length uu___857 @x1 @x5)))))
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.Common.fst(52,2-55,40)
                 (not
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Common.fst(52,2-55,40)
                  (and
                   (BoxBool_proj_0
                    (Prims.uu___is_Nil
                     uu___858
                     @x0
                     (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                      uu___858
                      uu___857
                      (Prims.list uu___858 @x0)
                      (Prims.list uu___857 @x1)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___858
                       uu___857
                       (Prims.list uu___858 @x0)
                       (Prims.list uu___857 @x1)
                       @x4
                       @x5))))
                   (BoxBool_proj_0
                    (Prims.uu___is_Nil
                     uu___857
                     @x1
                     (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                      uu___858
                      uu___857
                      (Prims.list uu___858 @x0)
                      (Prims.list uu___857 @x1)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___858
                       uu___857
                       (Prims.list uu___858 @x0)
                       (Prims.list uu___857 @x1)
                       @x4
                       @x5))))))
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType
                      @x9
                      (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                       uu___856
                       uu___858
                       uu___857
                       @x2
                       @x0
                       @x4
                       @x1
                       @x5))
                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
                     (forall ((@x10 Term))
                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                       (Valid
                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                        (ApplyTT @x9 @x10))
                       :pattern ((ApplyTT @x9 @x10))
                       :qid @query.8))
                     (BoxBool_proj_0
                      (Prims.uu___is_Cons
                       uu___858
                       @x0
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                        uu___858
                        uu___857
                        (Prims.list uu___858 @x0)
                        (Prims.list uu___857 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         uu___858
                         uu___857
                         (Prims.list uu___858 @x0)
                         (Prims.list uu___857 @x1)
                         @x4
                         @x5))))
                     (BoxBool_proj_0
                      (Prims.uu___is_Cons
                       uu___857
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        uu___858
                        uu___857
                        (Prims.list uu___858 @x0)
                        (Prims.list uu___857 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         uu___858
                         uu___857
                         (Prims.list uu___858 @x0)
                         (Prims.list uu___857 @x1)
                         @x4
                         @x5)))))
                    ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Common.fst(52,2-55,40)
                    (forall ((@x10 Term))
                     (! (implies
                       (HasType @x10 @x0)
                       ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Common.fst(52,2-55,40)
                       (forall ((@x11 Term))
                        (! (implies
                          (HasType @x11 (Prims.list uu___858 @x0))
                          ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Common.fst(52,2-55,40)
                          (forall ((@x12 Term))
                           (! (implies
                             (HasType @x12 @x1)
                             ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Common.fst(52,2-55,40)
                             (forall ((@x13 Term))
                              (! (implies
                                (HasType @x13 (Prims.list uu___857 @x1))
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x14
                                     (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                                      uu___856
                                      uu___858
                                      uu___857
                                      @x2
                                      @x0
                                      @x4
                                      @x1
                                      @x5))
                                    ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
                                    (forall ((@x15 Term))
                                     (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                      (Valid
                                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                       (ApplyTT @x14 @x15))
                                      :pattern ((ApplyTT @x14 @x15))
                                      :qid @query.14))
                                    ;; def=Pulse.Common.fst(52,8-54,16); use=Pulse.Common.fst(52,8-54,16)
                                    (=
                                     (FStar.Pervasives.Native.Mktuple2
                                      uu___858
                                      uu___857
                                      (Prims.list uu___858 @x0)
                                      (Prims.list uu___857 @x1)
                                      @x4
                                      @x5)
                                     (FStar.Pervasives.Native.Mktuple2
                                      uu___858
                                      uu___857
                                      (Prims.list uu___858 @x0)
                                      (Prims.list uu___857 @x1)
                                      (Prims.Cons uu___858 @x0 @x10 @x11)
                                      (Prims.Cons uu___857 @x1 @x12 @x13))))
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x15
                                        (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                                         uu___856
                                         uu___858
                                         uu___857
                                         @x2
                                         @x0
                                         @x4
                                         @x1
                                         @x5))
                                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
                                       (forall ((@x16 Term))
                                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                         (Valid
                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                          (ApplyTT @x15 @x16))
                                         :pattern ((ApplyTT @x15 @x16))
                                         :qid @query.16)))
                                      ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Common.fst(54,20-54,21)
                                      (forall ((@x16 Term))
                                       (! (implies
                                         (HasType @x16 @x2)
                                         (forall ((@x17 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x17
                                              (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                                               uu___856
                                               uu___858
                                               uu___857
                                               @x2
                                               @x0
                                               @x4
                                               @x1
                                               @x5))
                                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
                                             (forall ((@x18 Term))
                                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                               (Valid
                                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                                (ApplyTT @x17 @x18))
                                               :pattern ((ApplyTT @x17 @x18))
                                               :qid @query.19)))
                                            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Common.fst(52,2-55,40)
                                            (forall ((@x18 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x18
                                                 (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                                                  uu___856
                                                  uu___858
                                                  uu___857
                                                  @x2
                                                  @x0
                                                  @x11
                                                  @x1
                                                  @x13))
                                                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Common.fst(52,2-55,40)
                                                (forall ((@x19 Term))
                                                 (! (implies
                                                   (forall ((@x20 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x20
                                                        (Tm_arrow_3e6cdee99e9dc681f2c99b7065f66e2f
                                                         uu___856
                                                         uu___858
                                                         uu___857
                                                         @x2
                                                         @x0
                                                         @x4
                                                         @x1
                                                         @x5))
                                                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Common.fst(52,2-55,40)
                                                       (forall ((@x21 Term))
                                                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                                         (Valid
                                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                                          (ApplyTT @x20 @x21))
                                                         :pattern ((ApplyTT @x20 @x21))
                                                         :qid @query.23)))
                                                      ;; def=Pulse.Common.fst(50,22-50,66); use=Pulse.Common.fst(54,20-54,44)
                                                      (or
                                                       label_3
                                                       ;; def=Pulse.Common.fst(50,22-50,66); use=Pulse.Common.fst(54,20-54,44)
                                                       (=
                                                        (FStar.List.Tot.Base.length
                                                         uu___856
                                                         @x2
                                                         (Prims.Cons uu___856 @x2 @x16 @x19))
                                                        (Prims.min
                                                         (FStar.List.Tot.Base.length
                                                          uu___858
                                                          @x0
                                                          @x4)
                                                         (FStar.List.Tot.Base.length
                                                          uu___857
                                                          @x1
                                                          @x5)))))
                                                     :qid @query.22))
                                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                                   (Valid
                                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Common.fst(52,2-55,40)
                                                    (ApplyTT @x18 @x19)))
                                                  :weight 0
                                                  :pattern ((ApplyTT @x18 @x19))
                                                  :qid @query.21)))
                                               ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Common.fst(54,29-54,36)
                                               (forall ((@x19 Term))
                                                (! (implies
                                                  (HasType
                                                   @x19
                                                   (Tm_refine_a8cb84a2f0f16f83bed2bc73fd826c55
                                                    uu___856
                                                    uu___858
                                                    uu___857
                                                    @x2
                                                    @x0
                                                    @x11
                                                    @x1
                                                    @x13))
                                                  ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=Pulse.Common.fst(52,2-55,40)
                                                  (Valid
                                                   ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=Pulse.Common.fst(52,2-55,40)
                                                   (ApplyTT @x18 @x19)))
                                                 :qid @query.24)))
                                              :qid @query.20)))
                                           :qid @query.18)))
                                        :qid @query.17)))
                                     :qid @query.15)))
                                  :qid @query.13)))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10)))
                      :qid @query.9)))
                   :qid @query.7)))))
              :qid @query.5)))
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

; QUERY ID: (Pulse.Common.zipWith, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___592 () Universe)
; universe local constant
(declare-fun uu___591 () Universe)
; a : Type (Type)
(declare-fun x_e9180423ea572e0ce5bf20e1c447520b_2 () Term)
; binder_x_e9180423ea572e0ce5bf20e1c447520b_2
;;; Fact-ids: 
(assert
 (! (HasType x_e9180423ea572e0ce5bf20e1c447520b_2 (Tm_type uu___592))
  :named binder_x_e9180423ea572e0ce5bf20e1c447520b_2))
; b : Type (Type)
(declare-fun x_86e6c924aff8594da23d2e8c3fdb39d8_3 () Term)
; binder_x_86e6c924aff8594da23d2e8c3fdb39d8_3
;;; Fact-ids: 
(assert
 (! (HasType x_86e6c924aff8594da23d2e8c3fdb39d8_3 (Tm_type uu___591))
  :named binder_x_86e6c924aff8594da23d2e8c3fdb39d8_3))
; l1 : Prims.list a (Prims.list a)
(declare-fun x_e9d0792d16e7b3a1f6bbfe434a48010d_4 () Term)
; binder_x_e9d0792d16e7b3a1f6bbfe434a48010d_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_e9d0792d16e7b3a1f6bbfe434a48010d_4
   (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2))
  :named binder_x_e9d0792d16e7b3a1f6bbfe434a48010d_4))
; l2 : Prims.list b (Prims.list b)
(declare-fun x_60cad0e310ff62148ea63a025fbac7be_5 () Term)
; binder_x_60cad0e310ff62148ea63a025fbac7be_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_60cad0e310ff62148ea63a025fbac7be_5
   (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3))
  :named binder_x_60cad0e310ff62148ea63a025fbac7be_5))
(declare-fun Tm_refine_1079f348345a9d74ab2951fcd45f2015 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(57,36-61,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1079f348345a9d74ab2951fcd45f2015))
  :named refinement_kinding_Tm_refine_1079f348345a9d74ab2951fcd45f2015))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(57,36-61,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x6))
      ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(57,36-61,13)
      ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(57,36-61,13)
      (or
       ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(59,26-61,13)
       (Valid
        ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(59,26-61,13)
        (Prims.precedes
         @u3
         @u3
         (Prims.list @u3 @x4)
         (Prims.list @u3 x_e9180423ea572e0ce5bf20e1c447520b_2)
         @x5
         x_e9d0792d16e7b3a1f6bbfe434a48010d_4))
       ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(57,36-61,13)
       (and
        ;; def=Pulse.Common.fst(57,36-59,20); use=Pulse.Common.fst(57,36-59,20)
        (Valid
         ;; def=Pulse.Common.fst(57,36-59,20); use=Pulse.Common.fst(57,36-59,20)
         (Prims.op_Equals_Equals_Equals
          @u3
          (Prims.list @u3 @x4)
          (Prims.list @u3 x_e9180423ea572e0ce5bf20e1c447520b_2)
          @x5
          x_e9d0792d16e7b3a1f6bbfe434a48010d_4))
        ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(59,26-61,13)
        (Valid
         ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(59,26-61,13)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x6)
          (Prims.list @u2 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
          @x1
          x_60cad0e310ff62148ea63a025fbac7be_5))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1079f348345a9d74ab2951fcd45f2015))
  :named refinement_interpretation_Tm_refine_1079f348345a9d74ab2951fcd45f2015))
; haseq for Tm_refine_1079f348345a9d74ab2951fcd45f2015
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(57,36-61,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1079f348345a9d74ab2951fcd45f2015))
  :named haseqTm_refine_1079f348345a9d74ab2951fcd45f2015))
(declare-fun Pulse.Common.zip (Universe Universe Term Term Term Term) Term)

(declare-fun Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,8-59,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16))
  :named refinement_kinding_Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,8-59,11)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u3 @u2 @x4 @x5)))
      ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(59,8-59,11)
      (=
       (FStar.List.Tot.Base.length
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2 @u3 @u2 @x4 @x5)
        @x1)
       (Prims.min (FStar.List.Tot.Base.length @u3 @x4 @x6) (FStar.List.Tot.Base.length @u2 @x5 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16))
  :named refinement_interpretation_Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16))
; haseq for Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,8-59,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Prims.list (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u1 @u0 @x2 @x3)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_7d10a56de25f5ab9e0618b54a21b3f16))
  :named haseqTm_refine_7d10a56de25f5ab9e0618b54a21b3f16))
; l1: list a -> l2: list b {l1 << l1 \/ l1 === l1 /\ l2 << l2}   -> l: list (a & b) {L.length l == min (L.length l1) (L.length l2)}
(declare-fun Tm_arrow_882c450498b2f6f3bd235592aaf72b94 (Universe Universe) Term)
; kinding_Tm_arrow_882c450498b2f6f3bd235592aaf72b94
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_882c450498b2f6f3bd235592aaf72b94))
  :named kinding_Tm_arrow_882c450498b2f6f3bd235592aaf72b94))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_882c450498b2f6f3bd235592aaf72b94))
  :named Pulse.Common_pre_typing_Tm_arrow_882c450498b2f6f3bd235592aaf72b94))
; interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Prims.list @u1 @x3))
          (HasType @x6 (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u2 @u1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u2 @u1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid Pulse.Common_interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94.1))
      (IsTotFun @x0)
      ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94.2))
      ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94.3))
      ;; def=Pulse.Common.fst(57,14-61,13); use=Pulse.Common.fst(57,36-61,13)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Prims.list @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94))
  :named Pulse.Common_interpretation_Tm_arrow_882c450498b2f6f3bd235592aaf72b94))
(declare-fun Pulse.Common.zip@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(59,8-59,11); use=Pulse.Common.fst(59,8-59,11)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Common.fst(59,8-59,11); use=Pulse.Common.fst(59,8-59,11)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.zip@tok @u0 @u1) @x2) @x3) @x4) @x5)
       (Pulse.Common.zip @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.zip@tok @u0 @u1) @x2) @x3) @x4) @x5))
      :pattern ((Pulse.Common.zip @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Common.zip.1))
    :pattern ((Pulse.Common.zip@tok @u0 @u1))
    :qid token_correspondence_Pulse.Common.zip))
  :named token_correspondence_Pulse.Common.zip))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(59,8-59,11); use=Pulse.Common.fst(59,8-59,11)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Pulse.Common.zip@tok @u0 @u1) (Tm_arrow_882c450498b2f6f3bd235592aaf72b94 @u0 @u1))
    :pattern ((Pulse.Common.zip@tok @u0 @u1))
    :qid function_token_typing_Pulse.Common.zip))
  :named function_token_typing_Pulse.Common.zip))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(59,8-59,11); use=Pulse.Common.fst(59,8-59,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Prims.list @u0 @x2))
      (HasType @x5 (Tm_refine_1079f348345a9d74ab2951fcd45f2015 @u1 @u0 @x2 @x4 @x3)))
     (HasType
      (Pulse.Common.zip @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_refine_7d10a56de25f5ab9e0618b54a21b3f16 @u1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((Pulse.Common.zip @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Common.zip))
  :named typing_Pulse.Common.zip))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_313fda83ba947c98cfdd4b781601973a (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,26-61,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_313fda83ba947c98cfdd4b781601973a @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_refine_313fda83ba947c98cfdd4b781601973a @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_313fda83ba947c98cfdd4b781601973a))
  :named refinement_kinding_Tm_refine_313fda83ba947c98cfdd4b781601973a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,26-61,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_313fda83ba947c98cfdd4b781601973a @u2 @u3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2
         @u3
         @u2
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3)))
      ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(59,26-61,13)
      (=
       (FStar.List.Tot.Base.length
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2
         @u3
         @u2
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3)
        @x1)
       (Prims.min
        (FStar.List.Tot.Base.length
         @u3
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_e9d0792d16e7b3a1f6bbfe434a48010d_4)
        (FStar.List.Tot.Base.length
         @u2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3
         x_60cad0e310ff62148ea63a025fbac7be_5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_313fda83ba947c98cfdd4b781601973a @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_313fda83ba947c98cfdd4b781601973a))
  :named refinement_interpretation_Tm_refine_313fda83ba947c98cfdd4b781601973a))
; haseq for Tm_refine_313fda83ba947c98cfdd4b781601973a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,26-61,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u1) (Tm_refine_313fda83ba947c98cfdd4b781601973a @u0 @u1)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Prims.list
        (U_max @u0 @u1)
        (FStar.Pervasives.Native.tuple2
         @u1
         @u0
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3)))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u1) (Tm_refine_313fda83ba947c98cfdd4b781601973a @u0 @u1))))
    :qid haseqTm_refine_313fda83ba947c98cfdd4b781601973a))
  :named haseqTm_refine_313fda83ba947c98cfdd4b781601973a))
(declare-fun Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f (Universe Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,26-61,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f))
  :named refinement_kinding_Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,26-61,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.list
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2
         @u3
         @u2
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3)))
      ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(59,26-61,13)
      (=
       (FStar.List.Tot.Base.length
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2
         @u3
         @u2
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3)
        @x1)
       (Prims.min
        (FStar.List.Tot.Base.length @u3 x_e9180423ea572e0ce5bf20e1c447520b_2 @x4)
        (FStar.List.Tot.Base.length @u2 x_86e6c924aff8594da23d2e8c3fdb39d8_3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f))
  :named refinement_interpretation_Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f))
; haseq for Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(58,6-58,69); use=Pulse.Common.fst(59,26-61,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Prims.list
        (U_max @u0 @u1)
        (FStar.Pervasives.Native.tuple2
         @u1
         @u0
         x_e9180423ea572e0ce5bf20e1c447520b_2
         x_86e6c924aff8594da23d2e8c3fdb39d8_3)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f))
  :named haseqTm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f))

; Encoding query formula : forall (k:
;   Prims.pure_post (l:
;       Prims.list (a & b)
;         { FStar.List.Tot.Base.length l ==
;           Prims.min (FStar.List.Tot.Base.length l1) (FStar.List.Tot.Base.length l2) })).
;   (forall (x:
;       l:
;       Prims.list (a & b)
;         { FStar.List.Tot.Base.length l ==
;           Prims.min (FStar.List.Tot.Base.length l1) (FStar.List.Tot.Base.length l2) }).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (forall (b: a) (b: Prims.list a) (b: b) (b: Prims.list b).
;       (l1, l2) == (b :: b, b :: b) ==>
;       (b << l1 \/ b === l1 /\ b << l2) /\
;       (forall (any_result: Prims.list b).
;           b == any_result ==>
;           (forall (any_result:
;               l:
;               Prims.list (a & b)
;                 { FStar.List.Tot.Base.length l ==
;                   Prims.min (FStar.List.Tot.Base.length b) (FStar.List.Tot.Base.length b) }).
;               Pulse.Common.zip b b == any_result ==>
;               (forall (any_result: Prims.list (a & b)).
;                   (b, b) :: Pulse.Common.zip b b == any_result ==>
;                   FStar.List.Tot.Base.length ((b, b) :: Pulse.Common.zip b b) ==
;                   Prims.min (FStar.List.Tot.Base.length l1) (FStar.List.Tot.Base.length l2))))) /\
;   (~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;     (forall (b: Prims.list a & Prims.list b).
;         (l1, l2) == b ==>
;         FStar.List.Tot.Base.length [] ==
;         Prims.min (FStar.List.Tot.Base.length l1) (FStar.List.Tot.Base.length l2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec zip’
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
         (U_max uu___591 uu___592)
         (Tm_refine_313fda83ba947c98cfdd4b781601973a uu___591 uu___592)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(59,26-61,13)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(59,26-61,13)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(59,26-61,13)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=Pulse.Common.fst(59,26-61,13)
      (and
       ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(59,26-61,13)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 x_e9180423ea572e0ce5bf20e1c447520b_2)
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(59,26-61,13)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(59,26-61,13)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(59,26-61,13)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3))
                    ;; def=Pulse.Common.fst(59,32-60,18); use=Pulse.Common.fst(59,32-60,18)
                    (=
                     (FStar.Pervasives.Native.Mktuple2
                      uu___592
                      uu___591
                      (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
                      (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                      x_e9d0792d16e7b3a1f6bbfe434a48010d_4
                      x_60cad0e310ff62148ea63a025fbac7be_5)
                     (FStar.Pervasives.Native.Mktuple2
                      uu___592
                      uu___591
                      (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
                      (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                      (Prims.Cons uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2 @x1 @x2)
                      (Prims.Cons uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3 @x3 @x4))))
                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(59,26-61,13)
                   (and
                    ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(60,39-60,41)
                    (or
                     label_1
                     ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(60,39-60,41)
                     (Valid
                      ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(60,39-60,41)
                      (Prims.precedes
                       uu___592
                       uu___592
                       (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
                       (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
                       @x2
                       x_e9d0792d16e7b3a1f6bbfe434a48010d_4))
                     ;; def=Pulse.Common.fst(57,36-61,13); use=Pulse.Common.fst(60,39-60,41)
                     (and
                      ;; def=Pulse.Common.fst(57,36-59,20); use=Pulse.Common.fst(60,39-60,41)
                      (Valid
                       ;; def=Pulse.Common.fst(57,36-59,20); use=Pulse.Common.fst(60,39-60,41)
                       (Prims.op_Equals_Equals_Equals
                        uu___592
                        (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
                        (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
                        @x2
                        x_e9d0792d16e7b3a1f6bbfe434a48010d_4))
                      ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(60,39-60,41)
                      (Valid
                       ;; def=Pulse.Common.fst(59,26-61,13); use=Pulse.Common.fst(60,39-60,41)
                       (Prims.precedes
                        uu___591
                        uu___591
                        (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                        (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                        @x4
                        x_60cad0e310ff62148ea63a025fbac7be_5))))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(59,26-61,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3))
                        ;; def=Pulse.Common.fst(57,49-60,18); use=Pulse.Common.fst(59,26-61,13)
                        (= @x4 @x5))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(59,26-61,13)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Tm_refine_e23e1e7f0e53b714ebe8ebe00d865f3f uu___591 uu___592 @x2 @x4))
                           ;; def=Prims.fst(578,20-578,22); use=Pulse.Common.fst(59,26-61,13)
                           (=
                            (Pulse.Common.zip
                             uu___592
                             uu___591
                             x_e9180423ea572e0ce5bf20e1c447520b_2
                             x_86e6c924aff8594da23d2e8c3fdb39d8_3
                             @x2
                             @x4)
                            @x6))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(59,26-61,13)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType
                               @x7
                               (Prims.list
                                (U_max uu___591 uu___592)
                                (FStar.Pervasives.Native.tuple2
                                 uu___592
                                 uu___591
                                 x_e9180423ea572e0ce5bf20e1c447520b_2
                                 x_86e6c924aff8594da23d2e8c3fdb39d8_3)))
                              ;; def=Pulse.Common.fst(58,6-60,42); use=Pulse.Common.fst(59,26-61,13)
                              (=
                               (Prims.Cons
                                (U_max uu___591 uu___592)
                                (FStar.Pervasives.Native.tuple2
                                 uu___592
                                 uu___591
                                 x_e9180423ea572e0ce5bf20e1c447520b_2
                                 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                                (FStar.Pervasives.Native.Mktuple2
                                 uu___592
                                 uu___591
                                 x_e9180423ea572e0ce5bf20e1c447520b_2
                                 x_86e6c924aff8594da23d2e8c3fdb39d8_3
                                 @x1
                                 @x3)
                                (Pulse.Common.zip
                                 uu___592
                                 uu___591
                                 x_e9180423ea572e0ce5bf20e1c447520b_2
                                 x_86e6c924aff8594da23d2e8c3fdb39d8_3
                                 @x2
                                 @x4))
                               @x7))
                             ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(60,22-60,42)
                             (or
                              label_2
                              ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(60,22-60,42)
                              (=
                               (FStar.List.Tot.Base.length
                                (U_max uu___591 uu___592)
                                (FStar.Pervasives.Native.tuple2
                                 uu___592
                                 uu___591
                                 x_e9180423ea572e0ce5bf20e1c447520b_2
                                 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                                (Prims.Cons
                                 (U_max uu___591 uu___592)
                                 (FStar.Pervasives.Native.tuple2
                                  uu___592
                                  uu___591
                                  x_e9180423ea572e0ce5bf20e1c447520b_2
                                  x_86e6c924aff8594da23d2e8c3fdb39d8_3)
                                 (FStar.Pervasives.Native.Mktuple2
                                  uu___592
                                  uu___591
                                  x_e9180423ea572e0ce5bf20e1c447520b_2
                                  x_86e6c924aff8594da23d2e8c3fdb39d8_3
                                  @x1
                                  @x3)
                                 (Pulse.Common.zip
                                  uu___592
                                  uu___591
                                  x_e9180423ea572e0ce5bf20e1c447520b_2
                                  x_86e6c924aff8594da23d2e8c3fdb39d8_3
                                  @x2
                                  @x4)))
                               (Prims.min
                                (FStar.List.Tot.Base.length
                                 uu___592
                                 x_e9180423ea572e0ce5bf20e1c447520b_2
                                 x_e9d0792d16e7b3a1f6bbfe434a48010d_4)
                                (FStar.List.Tot.Base.length
                                 uu___591
                                 x_86e6c924aff8594da23d2e8c3fdb39d8_3
                                 x_60cad0e310ff62148ea63a025fbac7be_5)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3)))
         :qid @query.2))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(59,26-61,13)
        (not
         ;; def=Pulse.Common.fst(60,6-60,18); use=Pulse.Common.fst(60,6-60,18)
         (and
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___592
            x_e9180423ea572e0ce5bf20e1c447520b_2
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             uu___592
             uu___591
             (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
             (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
             (FStar.Pervasives.Native.Mktuple2
              uu___592
              uu___591
              (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
              (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
              x_e9d0792d16e7b3a1f6bbfe434a48010d_4
              x_60cad0e310ff62148ea63a025fbac7be_5))))
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___591
            x_86e6c924aff8594da23d2e8c3fdb39d8_3
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             uu___592
             uu___591
             (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
             (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
             (FStar.Pervasives.Native.Mktuple2
              uu___592
              uu___591
              (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
              (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
              x_e9d0792d16e7b3a1f6bbfe434a48010d_4
              x_60cad0e310ff62148ea63a025fbac7be_5))))))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(59,26-61,13)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType
             @x1
             (FStar.Pervasives.Native.tuple2
              uu___592
              uu___591
              (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
              (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)))
            ;; def=Pulse.Common.fst(59,32-61,7); use=Pulse.Common.fst(59,32-61,7)
            (=
             (FStar.Pervasives.Native.Mktuple2
              uu___592
              uu___591
              (Prims.list uu___592 x_e9180423ea572e0ce5bf20e1c447520b_2)
              (Prims.list uu___591 x_86e6c924aff8594da23d2e8c3fdb39d8_3)
              x_e9d0792d16e7b3a1f6bbfe434a48010d_4
              x_60cad0e310ff62148ea63a025fbac7be_5)
             @x1))
           ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(61,11-61,13)
           (or
            label_3
            ;; def=Pulse.Common.fst(58,22-58,67); use=Pulse.Common.fst(61,11-61,13)
            (=
             (FStar.List.Tot.Base.length
              (U_max uu___591 uu___592)
              (FStar.Pervasives.Native.tuple2
               uu___592
               uu___591
               x_e9180423ea572e0ce5bf20e1c447520b_2
               x_86e6c924aff8594da23d2e8c3fdb39d8_3)
              (Prims.Nil
               (U_max uu___591 uu___592)
               (FStar.Pervasives.Native.tuple2
                uu___592
                uu___591
                x_e9180423ea572e0ce5bf20e1c447520b_2
                x_86e6c924aff8594da23d2e8c3fdb39d8_3)))
             (Prims.min
              (FStar.List.Tot.Base.length
               uu___592
               x_e9180423ea572e0ce5bf20e1c447520b_2
               x_e9d0792d16e7b3a1f6bbfe434a48010d_4)
              (FStar.List.Tot.Base.length
               uu___591
               x_86e6c924aff8594da23d2e8c3fdb39d8_3
               x_60cad0e310ff62148ea63a025fbac7be_5)))))
          :qid @query.9)))))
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

; QUERY ID: (Pulse.Common.zip, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun uu___292 () Universe)
; universe local constant
(declare-fun uu___291 () Universe)
; uu___ : Type (Type)
(declare-fun x_a1b87df1469632c6687b86cf5adf4f1d_2 () Term)
; binder_x_a1b87df1469632c6687b86cf5adf4f1d_2
;;; Fact-ids: 
(assert
 (! (HasType x_a1b87df1469632c6687b86cf5adf4f1d_2 (Tm_type uu___291))
  :named binder_x_a1b87df1469632c6687b86cf5adf4f1d_2))
; uu___ : Type (Type)
(declare-fun x_3d55b001441b868d4283c29b0b5cbcd3_3 () Term)
; binder_x_3d55b001441b868d4283c29b0b5cbcd3_3
;;; Fact-ids: 
(assert
 (! (HasType x_3d55b001441b868d4283c29b0b5cbcd3_3 (Tm_type uu___292))
  :named binder_x_3d55b001441b868d4283c29b0b5cbcd3_3))
; f : _: _ -> FStar.Pervasives.Native.option _ (_: _ -> FStar.Pervasives.Native.option _)
(declare-fun x_d33a53ecbf4ff976d254844392664b6b_4 () Term)
; _: _ -> option _
(declare-fun Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 (Universe Universe) Term)
; kinding_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4))
  :named kinding_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4))
  :named Pulse.Common_pre_typing_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4))
; interpretation_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_a1b87df1469632c6687b86cf5adf4f1d_2)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option @u1 x_3d55b001441b868d4283c29b0b5cbcd3_3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4))
  :named Pulse.Common_interpretation_Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4))
; binder_x_d33a53ecbf4ff976d254844392664b6b_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_d33a53ecbf4ff976d254844392664b6b_4
   (Tm_arrow_9b91d4eeca20beaf39d9322fbeab95a4 uu___292 uu___291))
  :named binder_x_d33a53ecbf4ff976d254844392664b6b_4))
; l : Prims.list _ (Prims.list _)
(declare-fun x_a083229a8d8497b667f00d932760a1ca_5 () Term)
; binder_x_a083229a8d8497b667f00d932760a1ca_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_a083229a8d8497b667f00d932760a1ca_5
   (Prims.list uu___291 x_a1b87df1469632c6687b86cf5adf4f1d_2))
  :named binder_x_a083229a8d8497b667f00d932760a1ca_5))

(declare-fun Tm_refine_b1aa28136f447559384e5470597b272f (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(63,18-68,16); use=Pulse.Common.fst(63,18-68,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b1aa28136f447559384e5470597b272f @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b1aa28136f447559384e5470597b272f @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b1aa28136f447559384e5470597b272f))
  :named refinement_kinding_Tm_refine_b1aa28136f447559384e5470597b272f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(63,18-68,16); use=Pulse.Common.fst(63,18-68,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b1aa28136f447559384e5470597b272f @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(63,22-68,16)
      ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(63,22-68,16)
      (Valid
       ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(63,22-68,16)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_a1b87df1469632c6687b86cf5adf4f1d_2)
        @x1
        x_a083229a8d8497b667f00d932760a1ca_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b1aa28136f447559384e5470597b272f @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b1aa28136f447559384e5470597b272f))
  :named refinement_interpretation_Tm_refine_b1aa28136f447559384e5470597b272f))
; haseq for Tm_refine_b1aa28136f447559384e5470597b272f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(63,18-68,16); use=Pulse.Common.fst(63,18-68,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b1aa28136f447559384e5470597b272f @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b1aa28136f447559384e5470597b272f @u0 @x1))))
    :qid haseqTm_refine_b1aa28136f447559384e5470597b272f))
  :named haseqTm_refine_b1aa28136f447559384e5470597b272f))
(declare-fun Pulse.Common.map_opt (Universe Universe Term Term Term Term) Term)


; f: (_: _ -> option _) -> l: list _ {l << l} -> option (list _)
(declare-fun Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf (Universe Universe) Term)
; kinding_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf))
  :named kinding_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf))
  :named Pulse.Common_pre_typing_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf))
; interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u2 @x4 @u1))
          (HasType @x6 (Tm_refine_b1aa28136f447559384e5470597b272f @u1 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.Pervasives.Native.option @u2 (Prims.list @u2 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid Pulse.Common_interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf.1))
      (IsTotFun @x0)
      ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf.2))
      ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf.3))
      ;; def=Pulse.Common.fst(22,14-68,16); use=Pulse.Common.fst(63,0-68,16)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf))
  :named Pulse.Common_interpretation_Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf))
(declare-fun Pulse.Common.map_opt@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.map_opt@tok @u0 @u1) @x2) @x3) @x4) @x5)
       (Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.map_opt@tok @u0 @u1) @x2) @x3) @x4) @x5))
      :pattern ((Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Common.map_opt.1))
    :pattern ((Pulse.Common.map_opt@tok @u0 @u1))
    :qid token_correspondence_Pulse.Common.map_opt))
  :named token_correspondence_Pulse.Common.map_opt))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Common.map_opt@tok @u0 @u1)
     (Tm_arrow_df75d08355ba4611fb6d5b3cb2dde2cf @u1 @u0))
    :pattern ((Pulse.Common.map_opt@tok @u0 @u1))
    :qid function_token_typing_Pulse.Common.map_opt))
  :named function_token_typing_Pulse.Common.map_opt))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u0 @x3 @u1))
      (HasType @x5 (Tm_refine_b1aa28136f447559384e5470597b272f @u1 @x2)))
     (HasType
      (Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.option @u0 (Prims.list @u0 @x3))))
    :pattern ((Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Common.map_opt))
  :named typing_Pulse.Common.map_opt))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option (Prims.list _))).
;   (forall (x: FStar.Pervasives.Native.option (Prims.list _)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: _) (b: Prims.list _).
;         l == b :: b ==> (forall (y: _). (* - Could not prove post-condition *) b << l)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map_opt’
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
         uu___292
         (FStar.Pervasives.Native.option
          uu___292
          (Prims.list uu___292 x_3d55b001441b868d4283c29b0b5cbcd3_3))))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(63,22-68,16)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(63,22-68,16)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(63,22-68,16)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(63,22-68,16)
      (and
       (implies
        ;; def=Pulse.Common.fst(63,18-63,19); use=Pulse.Common.fst(63,28-63,29)
        (and
         ;; def=Pulse.Common.fst(63,18-63,19); use=Pulse.Common.fst(63,28-63,29)
         (not
          ;; def=Pulse.Common.fst(63,18-63,19); use=Pulse.Common.fst(63,28-63,29)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___291
            x_a1b87df1469632c6687b86cf5adf4f1d_2
            x_a083229a8d8497b667f00d932760a1ca_5)))
         ;; def=Pulse.Common.fst(63,18-63,19); use=Pulse.Common.fst(63,28-63,29)
         (not
          ;; def=Pulse.Common.fst(63,18-63,19); use=Pulse.Common.fst(63,28-63,29)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___291
            x_a1b87df1469632c6687b86cf5adf4f1d_2
            x_a083229a8d8497b667f00d932760a1ca_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(63,22-68,16)
        (not
         ;; def=Pulse.Common.fst(63,18-63,19); use=Pulse.Common.fst(63,28-63,29)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___291
           x_a1b87df1469632c6687b86cf5adf4f1d_2
           x_a083229a8d8497b667f00d932760a1ca_5)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(63,22-68,16)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_a1b87df1469632c6687b86cf5adf4f1d_2)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(63,22-68,16)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___291 x_a1b87df1469632c6687b86cf5adf4f1d_2))
               ;; def=Pulse.Common.fst(63,18-65,9); use=Pulse.Common.fst(63,28-65,9)
               (=
                x_a083229a8d8497b667f00d932760a1ca_5
                (Prims.Cons uu___291 x_a1b87df1469632c6687b86cf5adf4f1d_2 @x1 @x2)))
              ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(63,22-68,16)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_3d55b001441b868d4283c29b0b5cbcd3_3)
                 ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(67,24-67,26)
                 (or
                  label_2
                  ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(67,24-67,26)
                  (Valid
                   ;; def=Pulse.Common.fst(63,22-68,16); use=Pulse.Common.fst(67,24-67,26)
                   (Prims.precedes
                    uu___291
                    uu___291
                    (Prims.list uu___291 x_a1b87df1469632c6687b86cf5adf4f1d_2)
                    (Prims.list uu___291 x_a1b87df1469632c6687b86cf5adf4f1d_2)
                    @x2
                    x_a083229a8d8497b667f00d932760a1ca_5))))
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

; QUERY ID: (Pulse.Common.map_opt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___582 () Universe)
; universe local constant
(declare-fun uu___581 () Universe)
; universe local constant
(declare-fun uu___580 () Universe)
; a : Type (Type)
(declare-fun x_cb9cc921dfe83a9e4970f28f29660ac7_3 () Term)
; binder_x_cb9cc921dfe83a9e4970f28f29660ac7_3
;;; Fact-ids: 
(assert
 (! (HasType x_cb9cc921dfe83a9e4970f28f29660ac7_3 (Tm_type uu___582))
  :named binder_x_cb9cc921dfe83a9e4970f28f29660ac7_3))
; b : Type (Type)
(declare-fun x_1386327966eb2e172cb48b137f812fb6_4 () Term)
; binder_x_1386327966eb2e172cb48b137f812fb6_4
;;; Fact-ids: 
(assert
 (! (HasType x_1386327966eb2e172cb48b137f812fb6_4 (Tm_type uu___581))
  :named binder_x_1386327966eb2e172cb48b137f812fb6_4))
; z : Type (Type)
(declare-fun x_584e26572180a8a0c3795c8bc2f4378e_5 () Term)
; binder_x_584e26572180a8a0c3795c8bc2f4378e_5
;;; Fact-ids: 
(assert
 (! (HasType x_584e26572180a8a0c3795c8bc2f4378e_5 (Tm_type uu___580))
  :named binder_x_584e26572180a8a0c3795c8bc2f4378e_5))
; top : z (z)
(declare-fun x_42045843a5b149692be783279008c62a_6 () Term)
; binder_x_42045843a5b149692be783279008c62a_6
;;; Fact-ids: 
(assert
 (! (HasType x_42045843a5b149692be783279008c62a_6 x_584e26572180a8a0c3795c8bc2f4378e_5)
  :named binder_x_42045843a5b149692be783279008c62a_6))
; f : x: a{x << top} -> FStar.Pervasives.Native.option b (x: a{x << top} -> FStar.Pervasives.Native.option b)
(declare-fun x_5431f8ec5c1762df173a9de18ff792e0_7 () Term)
(declare-fun Tm_refine_a8521c4ecf2325f7a80e18d41700a519 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a8521c4ecf2325f7a80e18d41700a519))
  :named refinement_kinding_Tm_refine_a8521c4ecf2325f7a80e18d41700a519))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
      ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(70,47-70,55)
      (Valid
       ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(70,47-70,55)
       (Prims.precedes
        @u2
        @u3
        x_cb9cc921dfe83a9e4970f28f29660ac7_3
        x_584e26572180a8a0c3795c8bc2f4378e_5
        @x1
        x_42045843a5b149692be783279008c62a_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_a8521c4ecf2325f7a80e18d41700a519))
  :named refinement_interpretation_Tm_refine_a8521c4ecf2325f7a80e18d41700a519))
; haseq for Tm_refine_a8521c4ecf2325f7a80e18d41700a519
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_cb9cc921dfe83a9e4970f28f29660ac7_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u0 @u1))))
    :qid haseqTm_refine_a8521c4ecf2325f7a80e18d41700a519))
  :named haseqTm_refine_a8521c4ecf2325f7a80e18d41700a519))
; x: a{x << top} -> option b
(declare-fun Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd (Universe Universe Universe) Term)
; kinding_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd))
  :named kinding_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd))
  :named Pulse.Common_pre_typing_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd))
; interpretation_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_a8521c4ecf2325f7a80e18d41700a519 @u1 @u2))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.Pervasives.Native.option @u3 x_1386327966eb2e172cb48b137f812fb6_4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd))
  :named Pulse.Common_interpretation_Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd))
; binder_x_5431f8ec5c1762df173a9de18ff792e0_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_5431f8ec5c1762df173a9de18ff792e0_7
   (Tm_arrow_2184f9c813cfe7ae71e9a744a0ce6fbd uu___582 uu___580 uu___581))
  :named binder_x_5431f8ec5c1762df173a9de18ff792e0_7))
; l : l: Prims.list a {l << top} (l: Prims.list a {l << top})
(declare-fun x_45f2da9e89a024d7877a48dddb1f7a3a_8 () Term)
(declare-fun Tm_refine_434fde56432d06b693166182f5bc06cf (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,71-70,93); use=Pulse.Common.fst(70,71-70,93)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_434fde56432d06b693166182f5bc06cf @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_434fde56432d06b693166182f5bc06cf @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_434fde56432d06b693166182f5bc06cf))
  :named refinement_kinding_Tm_refine_434fde56432d06b693166182f5bc06cf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,71-70,93); use=Pulse.Common.fst(70,71-70,93)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_434fde56432d06b693166182f5bc06cf @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_cb9cc921dfe83a9e4970f28f29660ac7_3))
      ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(70,83-70,91)
      (Valid
       ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(70,83-70,91)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
        x_584e26572180a8a0c3795c8bc2f4378e_5
        @x1
        x_42045843a5b149692be783279008c62a_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_434fde56432d06b693166182f5bc06cf @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_434fde56432d06b693166182f5bc06cf))
  :named refinement_interpretation_Tm_refine_434fde56432d06b693166182f5bc06cf))
; haseq for Tm_refine_434fde56432d06b693166182f5bc06cf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,71-70,93); use=Pulse.Common.fst(70,71-70,93)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_434fde56432d06b693166182f5bc06cf @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_cb9cc921dfe83a9e4970f28f29660ac7_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_434fde56432d06b693166182f5bc06cf @u0 @u1))))
    :qid haseqTm_refine_434fde56432d06b693166182f5bc06cf))
  :named haseqTm_refine_434fde56432d06b693166182f5bc06cf))
; binder_x_45f2da9e89a024d7877a48dddb1f7a3a_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_45f2da9e89a024d7877a48dddb1f7a3a_8
   (Tm_refine_434fde56432d06b693166182f5bc06cf uu___582 uu___580))
  :named binder_x_45f2da9e89a024d7877a48dddb1f7a3a_8))
(declare-fun Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
  :named refinement_kinding_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(70,47-70,55)
      (Valid
       ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(70,47-70,55)
       (Prims.precedes @u2 @u3 @x4 @x5 @x1 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
  :named refinement_interpretation_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
; haseq for Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
  :named haseqTm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
; x: a{x << top} -> option b
(declare-fun
 Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca
 (Universe Universe Term Term Term Universe Term)
 Term)
; kinding_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term))
   (! (HasType
     (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u1 @x2 @x3 @x4 @u5 @x6)
     (Tm_type (U_max @u5 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u1 @x2 @x3 @x4 @u5 @x6)
       (Tm_type (U_max @u5 @u0))))
    :qid kinding_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
  :named kinding_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u2 @u3 @x4 @x5 @x6 @u7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u2 @u3 @x4 @x5 @x6 @u7 @x8)))
    :qid Pulse.Common_pre_typing_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
  :named Pulse.Common_pre_typing_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
; interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u2 @x3 @x4 @x5 @u6 @x7))
     (and
      ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u1 @u2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x8) (FStar.Pervasives.Native.option @u6 @x7)))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Common_interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u2 @x3 @x4 @x5 @u6 @x7)))
    :qid Pulse.Common_interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
  :named Pulse.Common_interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
(declare-fun Tm_refine_ed6a983685936ccb8272951e9af106f4 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(70,30-76,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ed6a983685936ccb8272951e9af106f4))
  :named refinement_kinding_Tm_refine_ed6a983685936ccb8272951e9af106f4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(70,30-76,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(70,83-70,91)
      (Valid
       ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(70,83-70,91)
       (Prims.precedes @u2 @u3 (Prims.list @u2 @x4) @x5 @x1 @x6))
      ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(70,30-76,16)
      ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(70,30-76,16)
      (or
       ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(71,2-76,16)
       (Valid
        ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(71,2-76,16)
        (Prims.precedes
         @u3
         @u3
         @x5
         x_584e26572180a8a0c3795c8bc2f4378e_5
         @x6
         x_42045843a5b149692be783279008c62a_6))
       ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(70,30-76,16)
       (and
        ;; def=Pulse.Common.fst(70,30-70,33); use=Pulse.Common.fst(70,30-70,33)
        (Valid
         ;; def=Pulse.Common.fst(70,30-70,33); use=Pulse.Common.fst(70,30-70,33)
         (Prims.op_Equals_Equals_Equals
          @u3
          @x5
          x_584e26572180a8a0c3795c8bc2f4378e_5
          @x6
          x_42045843a5b149692be783279008c62a_6))
        ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(71,2-76,16)
        (Valid
         ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(71,2-76,16)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x4)
          (Prims.list @u2 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
          @x1
          x_45f2da9e89a024d7877a48dddb1f7a3a_8))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_ed6a983685936ccb8272951e9af106f4))
  :named refinement_interpretation_Tm_refine_ed6a983685936ccb8272951e9af106f4))
; haseq for Tm_refine_ed6a983685936ccb8272951e9af106f4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(70,30-76,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_ed6a983685936ccb8272951e9af106f4))
  :named haseqTm_refine_ed6a983685936ccb8272951e9af106f4))
(declare-fun
 Pulse.Common.map_opt_dec
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)



; top: z ->     f: (x: a{x << top} -> option b) ->     l: (l: list a {l << top}){top << top \/ top === top /\ l << l}   -> option (list b)
(declare-fun Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 (Universe Universe Universe) Term)
; kinding_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6))
  :named kinding_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6))
  :named Pulse.Common_pre_typing_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6))
; interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 @x6)
          (HasType @x8 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u3 @x4 @x6 @x7 @u2 @x5))
          (HasType @x9 (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u1 @u3 @x4 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9)
          (FStar.Pervasives.Native.option @u2 (Prims.list @u2 @x5))))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9))
        :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6.1))
      (IsTotFun @x0)
      ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6.2))
      ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6.3))
      ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6.4))
      ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 @x6))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6.5))
      ;; def=Pulse.Common.fst(70,27-76,16); use=Pulse.Common.fst(70,30-76,16)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 @x6)
          (HasType @x8 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u3 @x4 @x6 @x7 @u2 @x5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6))
  :named Pulse.Common_interpretation_Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6))
(declare-fun Pulse.Common.map_opt_dec@tok (Universe Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.map_opt_dec@tok @u0 @u1 @u2) @x3) @x4) @x5)
          @x6)
         @x7)
        @x8)
       (Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.map_opt_dec@tok @u0 @u1 @u2) @x3) @x4) @x5)
           @x6)
          @x7)
         @x8))
      :pattern ((Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_Pulse.Common.map_opt_dec.1))
    :pattern ((Pulse.Common.map_opt_dec@tok @u0 @u1 @u2))
    :qid token_correspondence_Pulse.Common.map_opt_dec))
  :named token_correspondence_Pulse.Common.map_opt_dec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Pulse.Common.map_opt_dec@tok @u0 @u1 @u2)
     (Tm_arrow_dededd190cb8d1b5fc20f7d8ffd959a6 @u0 @u1 @u2))
    :pattern ((Pulse.Common.map_opt_dec@tok @u0 @u1 @u2))
    :qid function_token_typing_Pulse.Common.map_opt_dec))
  :named function_token_typing_Pulse.Common.map_opt_dec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x5)
      (HasType @x7 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u2 @x3 @x5 @x6 @u1 @x4))
      (HasType @x8 (Tm_refine_ed6a983685936ccb8272951e9af106f4 @u0 @u2 @x3 @x5 @x6)))
     (HasType
      (Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Pervasives.Native.option @u1 (Prims.list @u1 @x4))))
    :pattern ((Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Common.map_opt_dec))
  :named typing_Pulse.Common.map_opt_dec))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option (Prims.list b))).
;   (forall (x: FStar.Pervasives.Native.option (Prims.list b)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         b << top /\
;         (forall (any_result: a).
;             b == any_result ==>
;             (forall (any_result: FStar.Pervasives.Native.option b).
;                 f b == any_result ==>
;                 (forall (y: b).
;                     (* - Could not prove post-condition *) b << top /\ (top << top \/ b << l))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map_opt_dec’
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
         uu___581
         (FStar.Pervasives.Native.option
          uu___581
          (Prims.list uu___581 x_1386327966eb2e172cb48b137f812fb6_4))))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(71,2-76,16)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(71,2-76,16)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(71,2-76,16)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(71,2-76,16)
      (and
       (implies
        ;; def=Pulse.Common.fst(70,72-70,73); use=Pulse.Common.fst(71,8-71,9)
        (and
         ;; def=Pulse.Common.fst(70,72-70,73); use=Pulse.Common.fst(71,8-71,9)
         (not
          ;; def=Pulse.Common.fst(70,72-70,73); use=Pulse.Common.fst(71,8-71,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___582
            x_cb9cc921dfe83a9e4970f28f29660ac7_3
            x_45f2da9e89a024d7877a48dddb1f7a3a_8)))
         ;; def=Pulse.Common.fst(70,72-70,73); use=Pulse.Common.fst(71,8-71,9)
         (not
          ;; def=Pulse.Common.fst(70,72-70,73); use=Pulse.Common.fst(71,8-71,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___582
            x_cb9cc921dfe83a9e4970f28f29660ac7_3
            x_45f2da9e89a024d7877a48dddb1f7a3a_8))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(71,2-76,16)
        (not
         ;; def=Pulse.Common.fst(70,72-70,73); use=Pulse.Common.fst(71,8-71,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___582
           x_cb9cc921dfe83a9e4970f28f29660ac7_3
           x_45f2da9e89a024d7877a48dddb1f7a3a_8)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(71,2-76,16)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(71,2-76,16)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___582 x_cb9cc921dfe83a9e4970f28f29660ac7_3))
               ;; def=Pulse.Common.fst(70,72-73,9); use=Pulse.Common.fst(71,8-73,9)
               (=
                x_45f2da9e89a024d7877a48dddb1f7a3a_8
                (Prims.Cons uu___582 x_cb9cc921dfe83a9e4970f28f29660ac7_3 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(71,2-76,16)
              (and
               ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(74,15-74,16)
               (or
                label_2
                ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(74,15-74,16)
                (Valid
                 ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(74,15-74,16)
                 (Prims.precedes
                  uu___582
                  uu___580
                  x_cb9cc921dfe83a9e4970f28f29660ac7_3
                  x_584e26572180a8a0c3795c8bc2f4378e_5
                  @x1
                  x_42045843a5b149692be783279008c62a_6)))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(71,2-76,16)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
                   ;; def=Pulse.Common.fst(70,43-73,5); use=Pulse.Common.fst(71,2-76,16)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(71,2-76,16)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType
                       @x4
                       (FStar.Pervasives.Native.option uu___581 x_1386327966eb2e172cb48b137f812fb6_4))
                      ;; def=Pulse.Common.fst(22,12-74,16); use=Pulse.Common.fst(71,2-76,16)
                      (= (ApplyTT x_5431f8ec5c1762df173a9de18ff792e0_7 @x1) @x4))
                     ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(71,2-76,16)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 x_1386327966eb2e172cb48b137f812fb6_4)
                        ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(75,32-75,34)
                        (and
                         ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(75,32-75,34)
                         (or
                          label_3
                          ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(75,32-75,34)
                          (Valid
                           ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(75,32-75,34)
                           (Prims.precedes
                            uu___582
                            uu___580
                            (Prims.list uu___582 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
                            x_584e26572180a8a0c3795c8bc2f4378e_5
                            @x2
                            x_42045843a5b149692be783279008c62a_6)))
                         ;; def=Pulse.Common.fst(70,30-76,16); use=Pulse.Common.fst(75,32-75,34)
                         (or
                          label_4
                          ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(75,32-75,34)
                          (Valid
                           ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(75,32-75,34)
                           (Prims.precedes
                            uu___580
                            uu___580
                            x_584e26572180a8a0c3795c8bc2f4378e_5
                            x_584e26572180a8a0c3795c8bc2f4378e_5
                            x_42045843a5b149692be783279008c62a_6
                            x_42045843a5b149692be783279008c62a_6))
                          ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(75,32-75,34)
                          (Valid
                           ;; def=Pulse.Common.fst(71,2-76,16); use=Pulse.Common.fst(75,32-75,34)
                           (Prims.precedes
                            uu___582
                            uu___582
                            (Prims.list uu___582 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
                            (Prims.list uu___582 x_cb9cc921dfe83a9e4970f28f29660ac7_3)
                            @x2
                            x_45f2da9e89a024d7877a48dddb1f7a3a_8)))))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4))))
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

; QUERY ID: (Pulse.Common.map_opt_dec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___428 () Universe)
; universe local constant
(declare-fun uu___427 () Universe)
; a : Type (Type)
(declare-fun x_872ed4afc83346f945c1048ab609ada7_2 () Term)
; binder_x_872ed4afc83346f945c1048ab609ada7_2
;;; Fact-ids: 
(assert
 (! (HasType x_872ed4afc83346f945c1048ab609ada7_2 (Tm_type uu___428))
  :named binder_x_872ed4afc83346f945c1048ab609ada7_2))
; b : Type (Type)
(declare-fun x_8f8db4d1775c23e3f04e22901dbf64db_3 () Term)
; binder_x_8f8db4d1775c23e3f04e22901dbf64db_3
;;; Fact-ids: 
(assert
 (! (HasType x_8f8db4d1775c23e3f04e22901dbf64db_3 (Tm_type uu___427))
  :named binder_x_8f8db4d1775c23e3f04e22901dbf64db_3))
; f : _: a -> FStar.Pervasives.Native.option (Prims.list b) (_: a -> FStar.Pervasives.Native.option (Prims.list b))
(declare-fun x_e2372d407df2fd23603ea15a33f0c5d8_4 () Term)
; _: a -> option (list b)
(declare-fun Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 (Universe Universe) Term)
; kinding_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07))
  :named kinding_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07))
  :named Pulse.Common_pre_typing_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07))
; interpretation_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_872ed4afc83346f945c1048ab609ada7_2)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option @u1 (Prims.list @u1 x_8f8db4d1775c23e3f04e22901dbf64db_3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07))
  :named Pulse.Common_interpretation_Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07))
; binder_x_e2372d407df2fd23603ea15a33f0c5d8_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_e2372d407df2fd23603ea15a33f0c5d8_4
   (Tm_arrow_c397ff1eda9e8ba42bdc82eabe727b07 uu___427 uu___428))
  :named binder_x_e2372d407df2fd23603ea15a33f0c5d8_4))
; l : Prims.list a (Prims.list a)
(declare-fun x_07e99e6c968cf97a230e0e0bf54f0629_5 () Term)
; binder_x_07e99e6c968cf97a230e0e0bf54f0629_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_07e99e6c968cf97a230e0e0bf54f0629_5
   (Prims.list uu___428 x_872ed4afc83346f945c1048ab609ada7_2))
  :named binder_x_07e99e6c968cf97a230e0e0bf54f0629_5))
; _: a -> option (list b)
(declare-fun Tm_arrow_b3c66cd8848d092d882f42ccd089142c (Term Universe Term Universe) Term)
; kinding_Tm_arrow_b3c66cd8848d092d882f42ccd089142c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_b3c66cd8848d092d882f42ccd089142c))
  :named kinding_Tm_arrow_b3c66cd8848d092d882f42ccd089142c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x2 @u3 @x4 @u5)))
    :qid Pulse.Common_pre_typing_Tm_arrow_b3c66cd8848d092d882f42ccd089142c))
  :named Pulse.Common_pre_typing_Tm_arrow_b3c66cd8848d092d882f42ccd089142c))
; interpretation_Tm_arrow_b3c66cd8848d092d882f42ccd089142c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x1 @u2 @x3 @u4))
     (and
      ;; def=Pulse.Common.fst(78,24-78,54); use=Pulse.Common.fst(78,34-78,54)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.Native.option @u2 (Prims.list @u2 @x3))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_b3c66cd8848d092d882f42ccd089142c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x1 @u2 @x3 @u4)))
    :qid Pulse.Common_interpretation_Tm_arrow_b3c66cd8848d092d882f42ccd089142c))
  :named Pulse.Common_interpretation_Tm_arrow_b3c66cd8848d092d882f42ccd089142c))
(declare-fun Tm_refine_08133795faae2a80be2e478562c65429 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,57-84,15); use=Pulse.Common.fst(78,57-84,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_08133795faae2a80be2e478562c65429 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_08133795faae2a80be2e478562c65429 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_08133795faae2a80be2e478562c65429))
  :named refinement_kinding_Tm_refine_08133795faae2a80be2e478562c65429))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,57-84,15); use=Pulse.Common.fst(78,57-84,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08133795faae2a80be2e478562c65429 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(79,2-84,15)
      ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(79,2-84,15)
      (Valid
       ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(79,2-84,15)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_872ed4afc83346f945c1048ab609ada7_2)
        @x1
        x_07e99e6c968cf97a230e0e0bf54f0629_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08133795faae2a80be2e478562c65429 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_08133795faae2a80be2e478562c65429))
  :named refinement_interpretation_Tm_refine_08133795faae2a80be2e478562c65429))
; haseq for Tm_refine_08133795faae2a80be2e478562c65429
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,57-84,15); use=Pulse.Common.fst(78,57-84,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_08133795faae2a80be2e478562c65429 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_08133795faae2a80be2e478562c65429 @u0 @x1))))
    :qid haseqTm_refine_08133795faae2a80be2e478562c65429))
  :named haseqTm_refine_08133795faae2a80be2e478562c65429))
(declare-fun Pulse.Common.concat_map_opt (Universe Universe Term Term Term Term) Term)


; f: (_: a -> option (list b)) -> l: list a {l << l} -> option (list b)
(declare-fun Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c (Universe Universe) Term)
; kinding_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c))
  :named kinding_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c))
  :named Pulse.Common_pre_typing_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c))
; interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x3 @u2 @x4 @u1))
          (HasType @x6 (Tm_refine_08133795faae2a80be2e478562c65429 @u1 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.Pervasives.Native.option @u2 (Prims.list @u2 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid Pulse.Common_interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c.1))
      (IsTotFun @x0)
      ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c.2))
      ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c.3))
      ;; def=Pulse.Common.fst(78,24-84,15); use=Pulse.Common.fst(78,24-84,15)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Common_interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c))
  :named Pulse.Common_interpretation_Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c))
(declare-fun Pulse.Common.concat_map_opt@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,8-78,22); use=Pulse.Common.fst(78,8-78,22)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Common.fst(78,8-78,22); use=Pulse.Common.fst(78,8-78,22)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.concat_map_opt@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (Pulse.Common.concat_map_opt @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Common.concat_map_opt@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((Pulse.Common.concat_map_opt @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Common.concat_map_opt.1))
    :pattern ((Pulse.Common.concat_map_opt@tok @u0 @u1))
    :qid token_correspondence_Pulse.Common.concat_map_opt))
  :named token_correspondence_Pulse.Common.concat_map_opt))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,8-78,22); use=Pulse.Common.fst(78,8-78,22)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Common.concat_map_opt@tok @u0 @u1)
     (Tm_arrow_12fef7e4cca4e4a125cf8b98ed15cf1c @u0 @u1))
    :pattern ((Pulse.Common.concat_map_opt@tok @u0 @u1))
    :qid function_token_typing_Pulse.Common.concat_map_opt))
  :named function_token_typing_Pulse.Common.concat_map_opt))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(78,8-78,22); use=Pulse.Common.fst(78,8-78,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_b3c66cd8848d092d882f42ccd089142c @x2 @u1 @x3 @u0))
      (HasType @x5 (Tm_refine_08133795faae2a80be2e478562c65429 @u0 @x2)))
     (HasType
      (Pulse.Common.concat_map_opt @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.option @u1 (Prims.list @u1 @x3))))
    :pattern ((Pulse.Common.concat_map_opt @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Common.concat_map_opt))
  :named typing_Pulse.Common.concat_map_opt))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option (Prims.list b))).
;   (forall (x: FStar.Pervasives.Native.option (Prims.list b)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==> (forall (y: Prims.list b). (* - Could not prove post-condition *) b << l)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec concat_map_opt’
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
         uu___427
         (FStar.Pervasives.Native.option
          uu___427
          (Prims.list uu___427 x_8f8db4d1775c23e3f04e22901dbf64db_3))))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Common.fst(79,2-84,15)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(79,2-84,15)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(79,2-84,15)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(79,2-84,15)
      (and
       (implies
        ;; def=Pulse.Common.fst(78,57-78,58); use=Pulse.Common.fst(79,8-79,9)
        (and
         ;; def=Pulse.Common.fst(78,57-78,58); use=Pulse.Common.fst(79,8-79,9)
         (not
          ;; def=Pulse.Common.fst(78,57-78,58); use=Pulse.Common.fst(79,8-79,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___428
            x_872ed4afc83346f945c1048ab609ada7_2
            x_07e99e6c968cf97a230e0e0bf54f0629_5)))
         ;; def=Pulse.Common.fst(78,57-78,58); use=Pulse.Common.fst(79,8-79,9)
         (not
          ;; def=Pulse.Common.fst(78,57-78,58); use=Pulse.Common.fst(79,8-79,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___428
            x_872ed4afc83346f945c1048ab609ada7_2
            x_07e99e6c968cf97a230e0e0bf54f0629_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(79,2-84,15)
        (not
         ;; def=Pulse.Common.fst(78,57-78,58); use=Pulse.Common.fst(79,8-79,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___428
           x_872ed4afc83346f945c1048ab609ada7_2
           x_07e99e6c968cf97a230e0e0bf54f0629_5)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(79,2-84,15)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_872ed4afc83346f945c1048ab609ada7_2)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(79,2-84,15)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___428 x_872ed4afc83346f945c1048ab609ada7_2))
               ;; def=Pulse.Common.fst(78,57-81,9); use=Pulse.Common.fst(79,8-81,9)
               (=
                x_07e99e6c968cf97a230e0e0bf54f0629_5
                (Prims.Cons uu___428 x_872ed4afc83346f945c1048ab609ada7_2 @x1 @x2)))
              ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(79,2-84,15)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Prims.list uu___427 x_8f8db4d1775c23e3f04e22901dbf64db_3))
                 ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(83,31-83,33)
                 (or
                  label_2
                  ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(83,31-83,33)
                  (Valid
                   ;; def=Pulse.Common.fst(79,2-84,15); use=Pulse.Common.fst(83,31-83,33)
                   (Prims.precedes
                    uu___428
                    uu___428
                    (Prims.list uu___428 x_872ed4afc83346f945c1048ab609ada7_2)
                    (Prims.list uu___428 x_872ed4afc83346f945c1048ab609ada7_2)
                    @x2
                    x_07e99e6c968cf97a230e0e0bf54f0629_5))))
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

; QUERY ID: (Pulse.Common.concat_map_opt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun
 Pulse.Common.map_opt_dec
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Common.map_opt_dec.fuel_instrumented
 (Fuel Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun Pulse.Common.op_let_Question (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_abs_0a59274a24394750f23023a6915ae507 (Universe Term Term) Term)
(declare-fun
 Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9
 (Term Universe Fuel Universe Universe Term Term Term Term Term)
 Term)
; ys: list _ -> option (list _)
(declare-fun Tm_arrow_30c1f228bf4fe3600e701d839af57df7 (Universe Term) Term)
; y: _ -> option (list _)
(declare-fun Tm_arrow_5448a7501dfad1351de4df7797963963 (Term Universe) Term)
; x: a{x << top} -> option b
(declare-fun
 Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca
 (Universe Universe Term Term Term Universe Term)
 Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
(declare-fun Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 (Universe Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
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
     (Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Pulse.Common.map_opt_dec.fuel_instrumented MaxFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :pattern ((Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid @fuel_correspondence_Pulse.Common.map_opt_dec.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Common.map_opt_dec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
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
     (Pulse.Common.map_opt_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :pattern
     ((Pulse.Common.map_opt_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid @fuel_irrelevance_Pulse.Common.map_opt_dec.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Common.map_opt_dec.fuel_instrumented))
; interpretation_Tm_arrow_30c1f228bf4fe3600e701d839af57df7
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Prims.fst(578,24-578,30); use=Pulse.Common.fst(67,4-67,8)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_30c1f228bf4fe3600e701d839af57df7 @u1 @x2))
     (and
      ;; def=Prims.fst(578,24-578,30); use=Pulse.Common.fst(67,4-67,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.list @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (FStar.Pervasives.Native.option @u1 (Prims.list @u1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_30c1f228bf4fe3600e701d839af57df7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_30c1f228bf4fe3600e701d839af57df7 @u1 @x2)))
    :qid Pulse.Common_interpretation_Tm_arrow_30c1f228bf4fe3600e701d839af57df7))
  :named Pulse.Common_interpretation_Tm_arrow_30c1f228bf4fe3600e701d839af57df7))
; interpretation_Tm_arrow_5448a7501dfad1351de4df7797963963
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(22,34-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5448a7501dfad1351de4df7797963963 @x1 @u2))
     (and
      ;; def=Pulse.Common.fst(22,34-68,16); use=Pulse.Common.fst(63,0-68,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (FStar.Pervasives.Native.option @u2 (Prims.list @u2 @x1))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_5448a7501dfad1351de4df7797963963.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5448a7501dfad1351de4df7797963963 @x1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_5448a7501dfad1351de4df7797963963))
  :named Pulse.Common_interpretation_Tm_arrow_5448a7501dfad1351de4df7797963963))
; interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u2 @x3 @x4 @x5 @u6 @x7))
     (and
      ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u1 @u2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x8) (FStar.Pervasives.Native.option @u6 @x7)))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Common_interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u2 @x3 @x4 @x5 @u6 @x7)))
    :qid Pulse.Common_interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
  :named Pulse.Common_interpretation_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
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
; Equation for Pulse.Common.op_let_Question
;;; Fact-ids: Name Pulse.Common.op_let_Question; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(22,5-22,9); use=Pulse.Common.fst(22,5-22,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Common.op_let_Question @u0 @u1 @x2 @x3 @x4 @x5)
     (let ((@lb6 @x4))
      (ite
       (is-FStar.Pervasives.Native.None @lb6)
       (FStar.Pervasives.Native.None @u1 @x3)
       (ite
        (is-FStar.Pervasives.Native.Some @lb6)
        (ApplyTT @x5 (FStar.Pervasives.Native.Some_@v @lb6))
        Tm_unit))))
    :pattern ((Pulse.Common.op_let_Question @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Common.op_let_Question))
  :named equation_Pulse.Common.op_let_Question))
; Equation for fuel-instrumented recursive function: Pulse.Common.map_opt_dec
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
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
      (HasType @x7 @x6)
      (HasType @x8 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u3 @x4 @x6 @x7 @u2 @x5))
      (HasType @x9 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u1 @u3 @x4 @x6 @x7)))
     (=
      (Pulse.Common.map_opt_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (let ((@lb10 @x9))
       (ite
        (is-Prims.Nil @lb10)
        (FStar.Pervasives.Native.Some @u2 (Prims.list @u2 @x5) (Prims.Nil @u2 @x5))
        (ite
         (is-Prims.Cons @lb10)
         (Pulse.Common.op_let_Question
          @u2
          @u2
          @x5
          (Prims.list @u2 @x5)
          (ApplyTT @x8 (Prims.Cons_@hd @lb10))
          (Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9 @x5 @u2 @u0 @u1 @u3 @x4 @x6 @x7 @x8 @lb10))
         Tm_unit)))))
    :weight 0
    :pattern
     ((Pulse.Common.map_opt_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_with_fuel_Pulse.Common.map_opt_dec.fuel_instrumented))
  :named equation_with_fuel_Pulse.Common.map_opt_dec.fuel_instrumented))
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
; haseq for Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1))))
    :qid haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; haseq for Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
  :named haseqTm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
; interpretation_Tm_abs_0a59274a24394750f23023a6915ae507
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(68,4-68,16); use=Pulse.Common.fst(68,4-68,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0a59274a24394750f23023a6915ae507 @u1 @x2 @x3) @x0)
     (FStar.Pervasives.Native.Some @u1 (Prims.list @u1 @x2) (Prims.Cons @u1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_0a59274a24394750f23023a6915ae507 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0a59274a24394750f23023a6915ae507))
  :named interpretation_Tm_abs_0a59274a24394750f23023a6915ae507))
; interpretation_Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(75,4-76,16); use=Pulse.Common.fst(75,4-76,16)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Fuel)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9 @x1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10) @x0)
     (Pulse.Common.op_let_Question
      @u2
      @u2
      (Prims.list @u2 @x1)
      (Prims.list @u2 @x1)
      (Pulse.Common.map_opt_dec.fuel_instrumented
       @u3
       @u4
       @u2
       @u5
       @x6
       @x1
       @x7
       @x8
       @x9
       (Prims.Cons_@tl @x10))
      (Tm_abs_0a59274a24394750f23023a6915ae507 @u2 @x1 @x0)))
    :pattern
     ((ApplyTT
       (Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9 @x1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9))
  :named interpretation_Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9))
; kinding_Tm_arrow_30c1f228bf4fe3600e701d839af57df7
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Prims.fst(578,24-578,30); use=Pulse.Common.fst(67,4-67,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_30c1f228bf4fe3600e701d839af57df7 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_30c1f228bf4fe3600e701d839af57df7 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_30c1f228bf4fe3600e701d839af57df7))
  :named kinding_Tm_arrow_30c1f228bf4fe3600e701d839af57df7))
; kinding_Tm_arrow_5448a7501dfad1351de4df7797963963
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(22,34-68,16); use=Pulse.Common.fst(63,0-68,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_5448a7501dfad1351de4df7797963963 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_5448a7501dfad1351de4df7797963963 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_5448a7501dfad1351de4df7797963963))
  :named kinding_Tm_arrow_5448a7501dfad1351de4df7797963963))
; kinding_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,69); use=Pulse.Common.fst(70,42-70,69)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term))
   (! (HasType
     (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u1 @x2 @x3 @x4 @u5 @x6)
     (Tm_type (U_max @u5 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u1 @x2 @x3 @x4 @u5 @x6)
       (Tm_type (U_max @u5 @u0))))
    :qid kinding_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
  :named kinding_Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2)
     (FStar.Pervasives.Native.Some_@v @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid proj_equation_FStar.Pervasives.Native.Some_@v))
  :named proj_equation_FStar.Pervasives.Native.Some_@v))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option @u2 @x3))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
      (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(70,47-70,55)
      (Valid
       ;; def=Pulse.Common.fst(70,47-70,55); use=Pulse.Common.fst(70,47-70,55)
       (Prims.precedes @u2 @u3 @x4 @x5 @x1 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
  :named refinement_interpretation_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement kinding
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,42-70,57); use=Pulse.Common.fst(70,42-70,57)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
  :named refinement_kinding_Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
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
      (HasType @x7 @x6)
      (HasType @x8 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u1 @u3 @x4 @x6 @x7 @u2 @x5))
      (HasType @x9 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u1 @u3 @x4 @x6 @x7)))
     (HasType
      (Pulse.Common.map_opt_dec.fuel_instrumented @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.option @u2 (Prims.list @u2 @x5))))
    :pattern ((Pulse.Common.map_opt_dec.fuel_instrumented @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid token_correspondence_Pulse.Common.map_opt_dec.fuel_instrumented))
  :named token_correspondence_Pulse.Common.map_opt_dec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (HasType (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.__proj__Some__item__v))
  :named typing_FStar.Pervasives.Native.__proj__Some__item__v))
; free var typing
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; free var typing
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(70,8-70,19); use=Pulse.Common.fst(70,8-70,19)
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x5)
      (HasType @x7 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u2 @x3 @x5 @x6 @u1 @x4))
      (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u2 @x3 @x5 @x6)))
     (HasType
      (Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Pervasives.Native.option @u1 (Prims.list @u1 @x4))))
    :pattern ((Pulse.Common.map_opt_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Common.map_opt_dec))
  :named typing_Pulse.Common.map_opt_dec))
; free var typing
;;; Fact-ids: Name Pulse.Common.op_let_Question; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(22,5-22,9); use=Pulse.Common.fst(22,5-22,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.option @u0 @x2))
      (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u1 @x3 @u0)))
     (HasType
      (Pulse.Common.op_let_Question @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.option @u1 @x3)))
    :pattern ((Pulse.Common.op_let_Question @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Common.op_let_Question))
  :named typing_Pulse.Common.op_let_Question))
; typing_Tm_abs_0a59274a24394750f23023a6915ae507
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(68,4-68,16); use=Pulse.Common.fst(68,4-68,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0a59274a24394750f23023a6915ae507 @u0 @x1 @x2)
     (Tm_arrow_30c1f228bf4fe3600e701d839af57df7 @u0 @x1))
    :pattern ((Tm_abs_0a59274a24394750f23023a6915ae507 @u0 @x1 @x2))
    :qid typing_Tm_abs_0a59274a24394750f23023a6915ae507))
  :named typing_Tm_abs_0a59274a24394750f23023a6915ae507))
; typing_Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9
;;; Fact-ids: Name Pulse.Common.map_opt_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(75,4-76,16); use=Pulse.Common.fst(75,4-76,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Fuel)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9 @x0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)
     (Tm_arrow_5448a7501dfad1351de4df7797963963 @x0 @u1))
    :pattern ((Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9 @x0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9))
  :named typing_Tm_abs_45dd8e4dc20ca22a6dff0743dd135fe9))
(push) ;; push{1
; universe local constant
(declare-fun uu___1196 () Universe)
; universe local constant
(declare-fun uu___1195 () Universe)
; universe local constant
(declare-fun uu___1194 () Universe)
; a : Type (Type)
(declare-fun x_cb642ffc7f6e7dd2eb08e159ad0184b4_3 () Term)
; binder_x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
;;; Fact-ids: 
(assert
 (! (HasType x_cb642ffc7f6e7dd2eb08e159ad0184b4_3 (Tm_type uu___1196))
  :named binder_x_cb642ffc7f6e7dd2eb08e159ad0184b4_3))
; b : Type (Type)
(declare-fun x_21aa66bfef4bc158197c2938b66c979f_4 () Term)
; binder_x_21aa66bfef4bc158197c2938b66c979f_4
;;; Fact-ids: 
(assert
 (! (HasType x_21aa66bfef4bc158197c2938b66c979f_4 (Tm_type uu___1195))
  :named binder_x_21aa66bfef4bc158197c2938b66c979f_4))
; z : Type (Type)
(declare-fun x_551273596bc05e8666c39459e126d115_5 () Term)
; binder_x_551273596bc05e8666c39459e126d115_5
;;; Fact-ids: 
(assert
 (! (HasType x_551273596bc05e8666c39459e126d115_5 (Tm_type uu___1194))
  :named binder_x_551273596bc05e8666c39459e126d115_5))
; top : z (z)
(declare-fun x_3bab4f12a530c5a44d6d2e91102b9099_6 () Term)
; binder_x_3bab4f12a530c5a44d6d2e91102b9099_6
;;; Fact-ids: 
(assert
 (! (HasType x_3bab4f12a530c5a44d6d2e91102b9099_6 x_551273596bc05e8666c39459e126d115_5)
  :named binder_x_3bab4f12a530c5a44d6d2e91102b9099_6))
; f : x: a{x << top} -> FStar.Pervasives.Native.option b (x: a{x << top} -> FStar.Pervasives.Native.option b)
(declare-fun x_82a92e179c6eaa0604b6d10775ff5076_7 () Term)
(declare-fun Tm_refine_19983b4f99a691137e25d2c27b03be70 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,52-86,67); use=Pulse.Common.fst(86,52-86,67)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_19983b4f99a691137e25d2c27b03be70))
  :named refinement_kinding_Tm_refine_19983b4f99a691137e25d2c27b03be70))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,52-86,67); use=Pulse.Common.fst(86,52-86,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)
      ;; def=Pulse.Common.fst(86,57-86,65); use=Pulse.Common.fst(86,57-86,65)
      (Valid
       ;; def=Pulse.Common.fst(86,57-86,65); use=Pulse.Common.fst(86,57-86,65)
       (Prims.precedes
        @u2
        @u3
        x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
        x_551273596bc05e8666c39459e126d115_5
        @x1
        x_3bab4f12a530c5a44d6d2e91102b9099_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_19983b4f99a691137e25d2c27b03be70))
  :named refinement_interpretation_Tm_refine_19983b4f99a691137e25d2c27b03be70))
; haseq for Tm_refine_19983b4f99a691137e25d2c27b03be70
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,52-86,67); use=Pulse.Common.fst(86,52-86,67)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u0 @u1))))
    :qid haseqTm_refine_19983b4f99a691137e25d2c27b03be70))
  :named haseqTm_refine_19983b4f99a691137e25d2c27b03be70))
; x: a{x << top} -> option b
(declare-fun Tm_arrow_e609e905e4a7c34a06309724bc8298c2 (Universe Universe Universe) Term)
; kinding_Tm_arrow_e609e905e4a7c34a06309724bc8298c2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,52-86,79); use=Pulse.Common.fst(86,52-86,79)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_e609e905e4a7c34a06309724bc8298c2))
  :named kinding_Tm_arrow_e609e905e4a7c34a06309724bc8298c2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,52-86,79); use=Pulse.Common.fst(86,52-86,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_e609e905e4a7c34a06309724bc8298c2))
  :named Pulse.Common_pre_typing_Tm_arrow_e609e905e4a7c34a06309724bc8298c2))
; interpretation_Tm_arrow_e609e905e4a7c34a06309724bc8298c2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,52-86,79); use=Pulse.Common.fst(86,52-86,79)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(86,52-86,79); use=Pulse.Common.fst(86,52-86,79)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_19983b4f99a691137e25d2c27b03be70 @u1 @u2))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.Pervasives.Native.option @u3 x_21aa66bfef4bc158197c2938b66c979f_4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_e609e905e4a7c34a06309724bc8298c2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_e609e905e4a7c34a06309724bc8298c2))
  :named Pulse.Common_interpretation_Tm_arrow_e609e905e4a7c34a06309724bc8298c2))
; binder_x_82a92e179c6eaa0604b6d10775ff5076_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_82a92e179c6eaa0604b6d10775ff5076_7
   (Tm_arrow_e609e905e4a7c34a06309724bc8298c2 uu___1196 uu___1194 uu___1195))
  :named binder_x_82a92e179c6eaa0604b6d10775ff5076_7))
; xs : xs: Prims.list a {xs << top} (xs: Prims.list a {xs << top})
(declare-fun x_cbf063112864ee29646aba6aa4551349_8 () Term)
(declare-fun Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,81-86,105); use=Pulse.Common.fst(86,81-86,105)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3))
  :named refinement_kinding_Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,81-86,105); use=Pulse.Common.fst(86,81-86,105)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3))
      ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(86,94-86,103)
      (Valid
       ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(86,94-86,103)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)
        x_551273596bc05e8666c39459e126d115_5
        @x1
        x_3bab4f12a530c5a44d6d2e91102b9099_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3))
  :named refinement_interpretation_Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3))
; haseq for Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,81-86,105); use=Pulse.Common.fst(86,81-86,105)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 @u0 @u1))))
    :qid haseqTm_refine_8c5a99ad99b17eaf41a768f3f87e83e3))
  :named haseqTm_refine_8c5a99ad99b17eaf41a768f3f87e83e3))
; binder_x_cbf063112864ee29646aba6aa4551349_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_cbf063112864ee29646aba6aa4551349_8
   (Tm_refine_8c5a99ad99b17eaf41a768f3f87e83e3 uu___1196 uu___1194))
  :named binder_x_cbf063112864ee29646aba6aa4551349_8))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Common.lemma_map_opt_dec_len
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.lemma_map_opt_dec_len@tok (Universe Universe Universe) Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (_: Prims.squash (Some? (Pulse.Common.map_opt_dec top f xs))).
;     (* - Could not prove post-condition *) Some? (Pulse.Common.map_opt_dec top f xs)) /\
; (forall (p: Prims.pure_post Prims.unit).
;     Some? (Pulse.Common.map_opt_dec top f xs) /\
;     (forall (pure_result: Prims.unit).
;         FStar.List.Tot.Base.length (Pulse.Common.map_opt_dec top f xs).v ==
;         FStar.List.Tot.Base.length xs ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;         (xs == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? xs) ==>
;           (forall (b: a) (b: Prims.list a).
;               xs == b :: b ==>
;               b << top /\ (top << top \/ b << xs) /\
;               (forall (any_result: Prims.list a).
;                   b == any_result ==>
;                   Some? (Pulse.Common.map_opt_dec top f b) /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.length (Pulse.Common.map_opt_dec top f b).v ==
;                       FStar.List.Tot.Base.length b ==>
;                       k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_opt_dec_len’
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
    ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(90,4-92,45)
    (forall ((@x0 Term))
     (! (implies
       (HasType
        @x0
        (Prims.squash
         (Prims.b2t
          (FStar.Pervasives.Native.uu___is_Some
           uu___1195
           (Prims.list uu___1195 x_21aa66bfef4bc158197c2938b66c979f_4)
           (Pulse.Common.map_opt_dec
            uu___1196
            uu___1195
            uu___1194
            x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
            x_21aa66bfef4bc158197c2938b66c979f_4
            x_551273596bc05e8666c39459e126d115_5
            x_3bab4f12a530c5a44d6d2e91102b9099_6
            x_82a92e179c6eaa0604b6d10775ff5076_7
            x_cbf063112864ee29646aba6aa4551349_8)))))
       ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(88,38-88,60)
       (or
        label_1
        ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(90,4-92,45)
        (BoxBool_proj_0
         (FStar.Pervasives.Native.uu___is_Some
          uu___1195
          (Prims.list uu___1195 x_21aa66bfef4bc158197c2938b66c979f_4)
          (Pulse.Common.map_opt_dec
           uu___1196
           uu___1195
           uu___1194
           x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
           x_21aa66bfef4bc158197c2938b66c979f_4
           x_551273596bc05e8666c39459e126d115_5
           x_3bab4f12a530c5a44d6d2e91102b9099_6
           x_82a92e179c6eaa0604b6d10775ff5076_7
           x_cbf063112864ee29646aba6aa4551349_8)))))
      :qid @query))
    ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(90,4-92,45)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Pulse.Common.fst(87,20-87,50); use=Pulse.Common.fst(90,4-92,45)
        (BoxBool_proj_0
         (FStar.Pervasives.Native.uu___is_Some
          uu___1195
          (Prims.list uu___1195 x_21aa66bfef4bc158197c2938b66c979f_4)
          (Pulse.Common.map_opt_dec
           uu___1196
           uu___1195
           uu___1194
           x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
           x_21aa66bfef4bc158197c2938b66c979f_4
           x_551273596bc05e8666c39459e126d115_5
           x_3bab4f12a530c5a44d6d2e91102b9099_6
           x_82a92e179c6eaa0604b6d10775ff5076_7
           x_cbf063112864ee29646aba6aa4551349_8)))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(90,4-92,45)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=Pulse.Common.fst(88,19-88,77); use=Pulse.Common.fst(90,4-92,45)
            (or
             label_3
             ;; def=Pulse.Common.fst(88,19-88,77); use=Pulse.Common.fst(90,4-92,45)
             (=
              (FStar.List.Tot.Base.length
               uu___1195
               x_21aa66bfef4bc158197c2938b66c979f_4
               (FStar.Pervasives.Native.__proj__Some__item__v
                uu___1195
                (Prims.list uu___1195 x_21aa66bfef4bc158197c2938b66c979f_4)
                (Pulse.Common.map_opt_dec
                 uu___1196
                 uu___1195
                 uu___1194
                 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
                 x_21aa66bfef4bc158197c2938b66c979f_4
                 x_551273596bc05e8666c39459e126d115_5
                 x_3bab4f12a530c5a44d6d2e91102b9099_6
                 x_82a92e179c6eaa0604b6d10775ff5076_7
                 x_cbf063112864ee29646aba6aa4551349_8)))
              (FStar.List.Tot.Base.length
               uu___1196
               x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
               x_cbf063112864ee29646aba6aa4551349_8))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(90,4-92,45)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(90,4-92,45)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(90,4-92,45)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(90,4-92,45)
             (ApplyTT @x0 @x1)))
          :qid @query.2)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(90,4-92,45)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(90,4-92,45)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(90,4-92,45)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(90,4-92,45)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(90,4-92,45)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(90,4-92,45)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.4)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(90,4-92,45)
          (and
           (implies
            ;; def=Pulse.Common.fst(86,82-86,84); use=Pulse.Common.fst(90,10-90,12)
            (and
             ;; def=Pulse.Common.fst(86,82-86,84); use=Pulse.Common.fst(90,10-90,12)
             (not
              ;; def=Pulse.Common.fst(86,82-86,84); use=Pulse.Common.fst(90,10-90,12)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___1196
                x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
                x_cbf063112864ee29646aba6aa4551349_8)))
             ;; def=Pulse.Common.fst(86,82-86,84); use=Pulse.Common.fst(90,10-90,12)
             (not
              ;; def=Pulse.Common.fst(86,82-86,84); use=Pulse.Common.fst(90,10-90,12)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___1196
                x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
                x_cbf063112864ee29646aba6aa4551349_8))))
            label_4)
           (implies
            ;; def=Pulse.Common.fst(86,82-91,8); use=Pulse.Common.fst(90,10-91,8)
            (=
             x_cbf063112864ee29646aba6aa4551349_8
             (Prims.Nil uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(90,4-92,45)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(90,4-92,45)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(90,4-92,45)
                (ApplyTT @x1 @x2)))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(90,4-92,45)
            (not
             ;; def=Pulse.Common.fst(86,82-86,84); use=Pulse.Common.fst(90,10-90,12)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___1196
               x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
               x_cbf063112864ee29646aba6aa4551349_8)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(90,4-92,45)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(90,4-92,45)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3))
                   ;; def=Pulse.Common.fst(86,82-92,11); use=Pulse.Common.fst(90,10-92,11)
                   (=
                    x_cbf063112864ee29646aba6aa4551349_8
                    (Prims.Cons uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3 @x2 @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(90,4-92,45)
                  (and
                   ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(92,43-92,45)
                   (or
                    label_5
                    ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(92,43-92,45)
                    (Valid
                     ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(92,43-92,45)
                     (Prims.precedes
                      uu___1196
                      uu___1194
                      (Prims.list uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)
                      x_551273596bc05e8666c39459e126d115_5
                      @x3
                      x_3bab4f12a530c5a44d6d2e91102b9099_6)))
                   ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(92,43-92,45)
                   (or
                    label_6
                    ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(92,43-92,45)
                    (Valid
                     ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(92,43-92,45)
                     (Prims.precedes
                      uu___1194
                      uu___1194
                      x_551273596bc05e8666c39459e126d115_5
                      x_551273596bc05e8666c39459e126d115_5
                      x_3bab4f12a530c5a44d6d2e91102b9099_6
                      x_3bab4f12a530c5a44d6d2e91102b9099_6))
                    ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(92,43-92,45)
                    (Valid
                     ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(92,43-92,45)
                     (Prims.precedes
                      uu___1196
                      uu___1196
                      (Prims.list uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)
                      (Prims.list uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3)
                      @x3
                      x_cbf063112864ee29646aba6aa4551349_8)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(90,4-92,45)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___1196 x_cb642ffc7f6e7dd2eb08e159ad0184b4_3))
                       ;; def=Pulse.Common.fst(86,82-92,11); use=Pulse.Common.fst(90,4-92,45)
                       (= @x3 @x4))
                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(92,15-92,36)
                      (and
                       ;; def=Pulse.Common.fst(87,20-87,50); use=Pulse.Common.fst(92,15-92,36)
                       (or
                        label_7
                        ;; def=Pulse.Common.fst(87,20-87,50); use=Pulse.Common.fst(92,15-92,36)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_Some
                          uu___1195
                          (Prims.list uu___1195 x_21aa66bfef4bc158197c2938b66c979f_4)
                          (Pulse.Common.map_opt_dec
                           uu___1196
                           uu___1195
                           uu___1194
                           x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
                           x_21aa66bfef4bc158197c2938b66c979f_4
                           x_551273596bc05e8666c39459e126d115_5
                           x_3bab4f12a530c5a44d6d2e91102b9099_6
                           x_82a92e179c6eaa0604b6d10775ff5076_7
                           @x3))))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(92,15-92,36)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.unit)
                           ;; def=Pulse.Common.fst(88,19-88,77); use=Pulse.Common.fst(92,15-92,36)
                           (=
                            (FStar.List.Tot.Base.length
                             uu___1195
                             x_21aa66bfef4bc158197c2938b66c979f_4
                             (FStar.Pervasives.Native.__proj__Some__item__v
                              uu___1195
                              (Prims.list uu___1195 x_21aa66bfef4bc158197c2938b66c979f_4)
                              (Pulse.Common.map_opt_dec
                               uu___1196
                               uu___1195
                               uu___1194
                               x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
                               x_21aa66bfef4bc158197c2938b66c979f_4
                               x_551273596bc05e8666c39459e126d115_5
                               x_3bab4f12a530c5a44d6d2e91102b9099_6
                               x_82a92e179c6eaa0604b6d10775ff5076_7
                               @x3)))
                            (FStar.List.Tot.Base.length
                             uu___1196
                             x_cb642ffc7f6e7dd2eb08e159ad0184b4_3
                             @x3)))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(92,15-92,36)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(92,15-92,36)
                           (ApplyTT @x1 @x5)))
                         :qid @query.9))))
                     :qid @query.8))))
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

; QUERY ID: (Pulse.Common.lemma_map_opt_dec_len, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1196 () Universe)
; universe local constant
(declare-fun uu___1195 () Universe)
; universe local constant
(declare-fun uu___1194 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





(declare-fun
 Tm_refine_3d56ef5e12704818c42eee71450068d4
 (Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3d56ef5e12704818c42eee71450068d4))
  :named refinement_kinding_Tm_refine_3d56ef5e12704818c42eee71450068d4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(86,94-86,103)
      (Valid
       ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(86,94-86,103)
       (Prims.precedes @u2 @u3 (Prims.list @u2 @x4) @x5 @x1 @x6))
      ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
      ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
      (or
       ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(90,4-92,45)
       (Valid
        ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(90,4-92,45)
        (Prims.precedes @u3 @u3 @x5 @x7 @x6 @x8))
       ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
       (and
        ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(86,40-86,43)
        (Valid
         ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(86,40-86,43)
         (Prims.op_Equals_Equals_Equals @u3 @x5 @x7 @x6 @x8))
        ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(90,4-92,45)
        (Valid
         ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(90,4-92,45)
         (Prims.precedes @u2 @u2 (Prims.list @u2 @x4) (Prims.list @u2 @x9) @x1 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_3d56ef5e12704818c42eee71450068d4))
  :named refinement_interpretation_Tm_refine_3d56ef5e12704818c42eee71450068d4))
; haseq for Tm_refine_3d56ef5e12704818c42eee71450068d4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       @u0
       (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        @u0
        (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_3d56ef5e12704818c42eee71450068d4))
  :named haseqTm_refine_3d56ef5e12704818c42eee71450068d4))


; Encoding query formula : forall (a: Type) (b: Type) (z: Type) (top: z)
;   (f: (x: a{x << top} -> FStar.Pervasives.Native.option b)) (xs: Prims.list a {xs << top}) (a: Type)
;   (b: Type) (z: Type) (top: z) (f: (x: a{x << top} -> FStar.Pervasives.Native.option b))
;   (xs: (xs: Prims.list a {xs << top}){top << top \/ top === top /\ xs << xs}).
;   (xs << top /\ (top << top \/ top === top /\ xs << xs) ==> xs << top) /\
;   (forall (any_result: xs: (xs: Prims.list a {xs << top}){top << top \/ top === top /\ xs << xs}).
;       xs == any_result ==>
;       (forall (any_result: FStar.Pervasives.Native.option (Prims.list b)).
;           Pulse.Common.map_opt_dec top f xs == any_result ==>
;           (forall (any_result: Prims.bool).
;               Some? (Pulse.Common.map_opt_dec top f xs) == any_result ==>
;               (forall (any_result: Prims.prop).
;                   Some? (Pulse.Common.map_opt_dec top f xs) == any_result ==>
;                   (xs << top /\ (top << top \/ top === top /\ xs << xs) ==> xs << top) /\
;                   (forall (_: Prims.squash (Some? (Pulse.Common.map_opt_dec top f xs))).
;                       (* - Could not prove post-condition *)
;                       (xs << top /\ (top << top \/ top === top /\ xs << xs) ==> xs << top) /\
;                       (forall (any_result:
;                           xs: (xs: Prims.list a {xs << top}){top << top \/ top === top /\ xs << xs})
;                         .
;                           xs == any_result ==>
;                           (forall (any_result: FStar.Pervasives.Native.option (Prims.list b)).
;                               Pulse.Common.map_opt_dec top f xs == any_result ==>
;                               Some? (Pulse.Common.map_opt_dec top f xs))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_opt_dec_len’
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
   ;; def=Pulse.Common.fst(86,0-92,45); use=Pulse.Common.fst(86,0-92,45)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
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
       (HasType @x0 (Tm_type uu___1196))
       (HasType @x1 (Tm_type uu___1195))
       (HasType @x2 (Tm_type uu___1194))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca uu___1196 uu___1194 @x0 @x2 @x3 uu___1195 @x1))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1196 uu___1194 @x0 @x2 @x3))
       (HasType @x6 (Tm_type uu___1196))
       (HasType @x7 (Tm_type uu___1195))
       (HasType @x8 (Tm_type uu___1194))
       (HasType @x9 @x8)
       (HasType
        @x10
        (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca uu___1196 uu___1194 @x6 @x8 @x9 uu___1195 @x7))
       (HasType
        @x11
        (Tm_refine_3d56ef5e12704818c42eee71450068d4 uu___1196 uu___1194 @x6 @x8 @x9 @x2 @x3 @x0 @x5)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(86,40-92,45)
      (and
       (implies
        ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(87,46-87,48)
        (and
         ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(87,46-87,48)
         (Valid
          ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(87,46-87,48)
          (Prims.precedes uu___1196 uu___1194 (Prims.list uu___1196 @x6) @x8 @x11 @x9))
         ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(87,46-87,48)
         ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(87,46-87,48)
         (or
          ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(87,46-87,48)
          (Valid
           ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(87,46-87,48)
           (Prims.precedes uu___1194 uu___1194 @x8 @x2 @x9 @x3))
          ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(87,46-87,48)
          (and
           ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(87,46-87,48)
           (Valid
            ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(87,46-87,48)
            (Prims.op_Equals_Equals_Equals uu___1194 @x8 @x2 @x9 @x3))
           ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(87,46-87,48)
           (Valid
            ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(87,46-87,48)
            (Prims.precedes
             uu___1196
             uu___1196
             (Prims.list uu___1196 @x6)
             (Prims.list uu___1196 @x0)
             @x11
             @x5)))))
        ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(87,46-87,48)
        (or
         label_1
         ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(87,46-87,48)
         (Valid
          ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(87,46-87,48)
          (Prims.precedes uu___1196 uu___1194 (Prims.list uu___1196 @x6) @x8 @x11 @x9))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(86,40-92,45)
       (forall ((@x12 Term))
        (! (implies
          (and
           (HasType
            @x12
            (Tm_refine_3d56ef5e12704818c42eee71450068d4
             uu___1196
             uu___1194
             @x6
             @x8
             @x9
             @x2
             @x3
             @x0
             @x5))
           ;; def=Pulse.Common.fst(70,72-86,84); use=Pulse.Common.fst(86,40-92,45)
           (= @x11 @x12))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(86,40-92,45)
          (forall ((@x13 Term))
           (! (implies
             (and
              (HasType @x13 (FStar.Pervasives.Native.option uu___1195 (Prims.list uu___1195 @x7)))
              ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(86,40-92,45)
              (=
               (Pulse.Common.map_opt_dec uu___1196 uu___1195 uu___1194 @x6 @x7 @x8 @x9 @x10 @x11)
               @x13))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(86,40-92,45)
             (forall ((@x14 Term))
              (! (implies
                (and
                 (HasType @x14 Prims.bool)
                 ;; def=Prims.fst(165,9-165,10); use=Pulse.Common.fst(86,40-92,45)
                 (=
                  (FStar.Pervasives.Native.uu___is_Some
                   uu___1195
                   (Prims.list uu___1195 @x7)
                   (Pulse.Common.map_opt_dec uu___1196 uu___1195 uu___1194 @x6 @x7 @x8 @x9 @x10 @x11))
                  @x14))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(86,40-92,45)
                (forall ((@x15 Term))
                 (! (implies
                   (and
                    (HasType @x15 Prims.prop)
                    ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Common.fst(86,40-92,45)
                    (=
                     (Prims.b2t
                      (FStar.Pervasives.Native.uu___is_Some
                       uu___1195
                       (Prims.list uu___1195 @x7)
                       (Pulse.Common.map_opt_dec
                        uu___1196
                        uu___1195
                        uu___1194
                        @x6
                        @x7
                        @x8
                        @x9
                        @x10
                        @x11)))
                     @x15))
                   ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
                   (and
                    (implies
                     ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,19-88,77)
                     (and
                      ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(88,19-88,77)
                      (Valid
                       ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(88,19-88,77)
                       (Prims.precedes uu___1196 uu___1194 (Prims.list uu___1196 @x6) @x8 @x11 @x9))
                      ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,19-88,77)
                      ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,19-88,77)
                      (or
                       ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,19-88,77)
                       (Valid
                        ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,19-88,77)
                        (Prims.precedes uu___1194 uu___1194 @x8 @x2 @x9 @x3))
                       ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,19-88,77)
                       (and
                        ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(88,19-88,77)
                        (Valid
                         ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(88,19-88,77)
                         (Prims.op_Equals_Equals_Equals uu___1194 @x8 @x2 @x9 @x3))
                        ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,19-88,77)
                        (Valid
                         ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,19-88,77)
                         (Prims.precedes
                          uu___1196
                          uu___1196
                          (Prims.list uu___1196 @x6)
                          (Prims.list uu___1196 @x0)
                          @x11
                          @x5)))))
                     ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(87,46-87,48)
                     (or
                      label_2
                      ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(88,19-88,77)
                      (Valid
                       ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(88,19-88,77)
                       (Prims.precedes uu___1196 uu___1194 (Prims.list uu___1196 @x6) @x8 @x11 @x9))))
                    ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(86,40-92,45)
                    (forall ((@x16 Term))
                     (! (implies
                       (HasType
                        @x16
                        (Prims.squash
                         (Prims.b2t
                          (FStar.Pervasives.Native.uu___is_Some
                           uu___1195
                           (Prims.list uu___1195 @x7)
                           (Pulse.Common.map_opt_dec
                            uu___1196
                            uu___1195
                            uu___1194
                            @x6
                            @x7
                            @x8
                            @x9
                            @x10
                            @x11)))))
                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(88,19-88,77)
                       (and
                        (implies
                         ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,57-88,59)
                         (and
                          ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(88,57-88,59)
                          (Valid
                           ;; def=Pulse.Common.fst(86,94-86,103); use=Pulse.Common.fst(88,57-88,59)
                           (Prims.precedes
                            uu___1196
                            uu___1194
                            (Prims.list uu___1196 @x6)
                            @x8
                            @x11
                            @x9))
                          ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,57-88,59)
                          ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,57-88,59)
                          (or
                           ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,57-88,59)
                           (Valid
                            ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,57-88,59)
                            (Prims.precedes uu___1194 uu___1194 @x8 @x2 @x9 @x3))
                           ;; def=Pulse.Common.fst(86,40-92,45); use=Pulse.Common.fst(88,57-88,59)
                           (and
                            ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(88,57-88,59)
                            (Valid
                             ;; def=Pulse.Common.fst(86,40-86,43); use=Pulse.Common.fst(88,57-88,59)
                             (Prims.op_Equals_Equals_Equals uu___1194 @x8 @x2 @x9 @x3))
                            ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,57-88,59)
                            (Valid
                             ;; def=Pulse.Common.fst(90,4-92,45); use=Pulse.Common.fst(88,57-88,59)
                             (Prims.precedes
                              uu___1196
                              uu___1196
                              (Prims.list uu___1196 @x6)
                              (Prims.list uu___1196 @x0)
                              @x11
                              @x5)))))
                         ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(88,57-88,59)
                         (or
                          label_3
                          ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(88,57-88,59)
                          (Valid
                           ;; def=Pulse.Common.fst(70,83-70,91); use=Pulse.Common.fst(88,57-88,59)
                           (Prims.precedes
                            uu___1196
                            uu___1194
                            (Prims.list uu___1196 @x6)
                            @x8
                            @x11
                            @x9))))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(88,19-88,77)
                        (forall ((@x17 Term))
                         (! (implies
                           (and
                            (HasType
                             @x17
                             (Tm_refine_3d56ef5e12704818c42eee71450068d4
                              uu___1196
                              uu___1194
                              @x6
                              @x8
                              @x9
                              @x2
                              @x3
                              @x0
                              @x5))
                            ;; def=Pulse.Common.fst(70,72-86,84); use=Pulse.Common.fst(88,19-88,77)
                            (= @x11 @x17))
                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(88,19-88,77)
                           (forall ((@x18 Term))
                            (! (implies
                              (and
                               (HasType
                                @x18
                                (FStar.Pervasives.Native.option uu___1195 (Prims.list uu___1195 @x7)))
                               ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(88,36-88,60)
                               (=
                                (Pulse.Common.map_opt_dec
                                 uu___1196
                                 uu___1195
                                 uu___1194
                                 @x6
                                 @x7
                                 @x8
                                 @x9
                                 @x10
                                 @x11)
                                @x18))
                              ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(88,38-88,60)
                              (or
                               label_4
                               ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(88,38-88,60)
                               (BoxBool_proj_0
                                (FStar.Pervasives.Native.uu___is_Some
                                 uu___1195
                                 (Prims.list uu___1195 @x7)
                                 (Pulse.Common.map_opt_dec
                                  uu___1196
                                  uu___1195
                                  uu___1194
                                  @x6
                                  @x7
                                  @x8
                                  @x9
                                  @x10
                                  @x11)))))
                             :qid @query.7)))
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

; QUERY ID: (Pulse.Common.lemma_map_opt_dec_len, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.map (Universe Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.List.Tot.Base.map.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term)
 Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5)
     (FStar.List.Tot.Base.map.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_correspondence_FStar.List.Tot.Base.map.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.map.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.List.Tot.Base.map.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.List.Tot.Base.map.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.List.Tot.Base.map.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.map.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.map.fuel_instrumented))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.map
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2))
      (HasType @x6 (Prims.list @u1 @x3)))
     (=
      (FStar.List.Tot.Base.map.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6)
      (let ((@lb7 @x6))
       (ite
        (is-Prims.Nil @lb7)
        (Prims.Nil @u2 @x4)
        (ite
         (is-Prims.Cons @lb7)
         (Prims.Cons
          @u2
          @x4
          (ApplyTT @x5 (Prims.Cons_@hd @lb7))
          (FStar.List.Tot.Base.map.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 (Prims.Cons_@tl @lb7)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.map.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6))
    :qid equation_with_fuel_FStar.List.Tot.Base.map.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.map.fuel_instrumented))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Lemma: FStar.List.Tot.Properties.map_lemma
;;; Fact-ids: Name FStar.List.Tot.Properties.map_lemma; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (Prims.list @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(276,31-276,60); use=FStar.List.Tot.Properties.fsti(276,31-276,60)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u1
       @x3
       (FStar.List.Tot.Base.map.fuel_instrumented ZFuel @u0 @u1 @x2 @x3 @x4 @x5))
      (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x2 @x5)))
    :pattern ((FStar.List.Tot.Base.map.fuel_instrumented ZFuel @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.List.Tot.Properties.map_lemma))
  :named lemma_FStar.List.Tot.Properties.map_lemma))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2))
      (HasType @x6 (Prims.list @u1 @x3)))
     (HasType
      (FStar.List.Tot.Base.map.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.list @u2 @x4)))
    :pattern ((FStar.List.Tot.Base.map.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid token_correspondence_FStar.List.Tot.Base.map.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.map.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (Prims.list @u0 @x2)))
     (HasType (FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5) (Prims.list @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.List.Tot.Base.map))
  :named typing_FStar.List.Tot.Base.map))
(push) ;; push{1
; universe local constant
(declare-fun uu___755 () Universe)
; universe local constant
(declare-fun uu___754 () Universe)
; 'a : Type (Type)
(declare-fun x_23008bccac694d8092e84e61bce877a9_2 () Term)
; binder_x_23008bccac694d8092e84e61bce877a9_2
;;; Fact-ids: 
(assert
 (! (HasType x_23008bccac694d8092e84e61bce877a9_2 (Tm_type uu___755))
  :named binder_x_23008bccac694d8092e84e61bce877a9_2))
; 'b : Type (Type)
(declare-fun x_eb67535a74bc946b95613c15a5f75b9e_3 () Term)
; binder_x_eb67535a74bc946b95613c15a5f75b9e_3
;;; Fact-ids: 
(assert
 (! (HasType x_eb67535a74bc946b95613c15a5f75b9e_3 (Tm_type uu___754))
  :named binder_x_eb67535a74bc946b95613c15a5f75b9e_3))
; f : _: 'a -> 'b (_: 'a -> 'b)
(declare-fun x_1b7f1e9b31fc97662a1622a1e7a9affd_4 () Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 (Universe Universe) Term)
; kinding_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(94,27-94,35); use=Pulse.Common.fst(94,27-94,35)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340))
  :named kinding_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(94,27-94,35); use=Pulse.Common.fst(94,27-94,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340))
  :named Pulse.Common_pre_typing_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340))
; interpretation_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(94,27-94,35); use=Pulse.Common.fst(94,27-94,35)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(94,27-94,35); use=Pulse.Common.fst(94,27-94,35)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_23008bccac694d8092e84e61bce877a9_2)
         (HasType (ApplyTT @x0 @x3) x_eb67535a74bc946b95613c15a5f75b9e_3))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340))
  :named Pulse.Common_interpretation_Tm_arrow_a41c7396ea9b3798499e3b574cbe9340))
; binder_x_1b7f1e9b31fc97662a1622a1e7a9affd_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_1b7f1e9b31fc97662a1622a1e7a9affd_4
   (Tm_arrow_a41c7396ea9b3798499e3b574cbe9340 uu___755 uu___754))
  :named binder_x_1b7f1e9b31fc97662a1622a1e7a9affd_4))
; xs : Prims.list 'a (Prims.list 'a)
(declare-fun x_46460b9877529acd7cf7abd41b084815_5 () Term)
; binder_x_46460b9877529acd7cf7abd41b084815_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_46460b9877529acd7cf7abd41b084815_5
   (Prims.list uu___755 x_23008bccac694d8092e84e61bce877a9_2))
  :named binder_x_46460b9877529acd7cf7abd41b084815_5))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Common.lemma_map_len (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.lemma_map_len@tok (Universe Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.length (FStar.List.Tot.Base.map f xs) == FStar.List.Tot.Base.length xs ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;       (xs == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? xs) ==>
;         (forall (b: 'a) (b: Prims.list 'a).
;             xs == b :: b ==>
;             b << xs /\
;             (forall (any_result: Prims.list 'a).
;                 b == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.List.Tot.Base.length (FStar.List.Tot.Base.map f b) ==
;                     FStar.List.Tot.Base.length b ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_len’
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
   ;; def=Pulse.Common.fst(97,4-99,33); use=Pulse.Common.fst(97,4-99,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(97,4-99,33)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Common.fst(95,10-95,48); use=Pulse.Common.fst(97,4-99,33)
           (or
            label_2
            ;; def=Pulse.Common.fst(95,10-95,48); use=Pulse.Common.fst(97,4-99,33)
            (=
             (FStar.List.Tot.Base.length
              uu___754
              x_eb67535a74bc946b95613c15a5f75b9e_3
              (FStar.List.Tot.Base.map
               uu___755
               uu___754
               x_23008bccac694d8092e84e61bce877a9_2
               x_eb67535a74bc946b95613c15a5f75b9e_3
               x_1b7f1e9b31fc97662a1622a1e7a9affd_4
               x_46460b9877529acd7cf7abd41b084815_5))
             (FStar.List.Tot.Base.length
              uu___755
              x_23008bccac694d8092e84e61bce877a9_2
              x_46460b9877529acd7cf7abd41b084815_5))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(97,4-99,33)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(97,4-99,33)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(97,4-99,33)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(97,4-99,33)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(97,4-99,33)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(97,4-99,33)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(97,4-99,33)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(97,4-99,33)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(97,4-99,33)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(97,4-99,33)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(97,4-99,33)
         (and
          (implies
           ;; def=Pulse.Common.fst(94,38-94,40); use=Pulse.Common.fst(97,10-97,12)
           (and
            ;; def=Pulse.Common.fst(94,38-94,40); use=Pulse.Common.fst(97,10-97,12)
            (not
             ;; def=Pulse.Common.fst(94,38-94,40); use=Pulse.Common.fst(97,10-97,12)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___755
               x_23008bccac694d8092e84e61bce877a9_2
               x_46460b9877529acd7cf7abd41b084815_5)))
            ;; def=Pulse.Common.fst(94,38-94,40); use=Pulse.Common.fst(97,10-97,12)
            (not
             ;; def=Pulse.Common.fst(94,38-94,40); use=Pulse.Common.fst(97,10-97,12)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___755
               x_23008bccac694d8092e84e61bce877a9_2
               x_46460b9877529acd7cf7abd41b084815_5))))
           label_3)
          (implies
           ;; def=Pulse.Common.fst(94,38-98,8); use=Pulse.Common.fst(97,10-98,8)
           (=
            x_46460b9877529acd7cf7abd41b084815_5
            (Prims.Nil uu___755 x_23008bccac694d8092e84e61bce877a9_2))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(97,4-99,33)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(97,4-99,33)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(97,4-99,33)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(97,4-99,33)
           (not
            ;; def=Pulse.Common.fst(94,38-94,40); use=Pulse.Common.fst(97,10-97,12)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___755
              x_23008bccac694d8092e84e61bce877a9_2
              x_46460b9877529acd7cf7abd41b084815_5)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(97,4-99,33)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_23008bccac694d8092e84e61bce877a9_2)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(97,4-99,33)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___755 x_23008bccac694d8092e84e61bce877a9_2))
                  ;; def=Pulse.Common.fst(94,38-99,11); use=Pulse.Common.fst(97,10-99,11)
                  (=
                   x_46460b9877529acd7cf7abd41b084815_5
                   (Prims.Cons uu___755 x_23008bccac694d8092e84e61bce877a9_2 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(97,4-99,33)
                 (and
                  ;; def=Pulse.Common.fst(97,4-99,33); use=Pulse.Common.fst(99,31-99,33)
                  (or
                   label_4
                   ;; def=Pulse.Common.fst(97,4-99,33); use=Pulse.Common.fst(99,31-99,33)
                   (Valid
                    ;; def=Pulse.Common.fst(97,4-99,33); use=Pulse.Common.fst(99,31-99,33)
                    (Prims.precedes
                     uu___755
                     uu___755
                     (Prims.list uu___755 x_23008bccac694d8092e84e61bce877a9_2)
                     (Prims.list uu___755 x_23008bccac694d8092e84e61bce877a9_2)
                     @x3
                     x_46460b9877529acd7cf7abd41b084815_5)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(97,4-99,33)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___755 x_23008bccac694d8092e84e61bce877a9_2))
                      ;; def=Pulse.Common.fst(94,38-99,11); use=Pulse.Common.fst(97,4-99,33)
                      (= @x3 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(99,15-99,28)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=Pulse.Common.fst(95,10-95,48); use=Pulse.Common.fst(99,15-99,28)
                         (=
                          (FStar.List.Tot.Base.length
                           uu___754
                           x_eb67535a74bc946b95613c15a5f75b9e_3
                           (FStar.List.Tot.Base.map
                            uu___755
                            uu___754
                            x_23008bccac694d8092e84e61bce877a9_2
                            x_eb67535a74bc946b95613c15a5f75b9e_3
                            x_1b7f1e9b31fc97662a1622a1e7a9affd_4
                            @x3))
                          (FStar.List.Tot.Base.length
                           uu___755
                           x_23008bccac694d8092e84e61bce877a9_2
                           @x3)))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(99,15-99,28)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(99,15-99,28)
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

; QUERY ID: (Pulse.Common.lemma_map_len, 1)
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
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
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
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
; Lemma: Pulse.Common.lemma_map_len
;;; Fact-ids: Name Pulse.Common.lemma_map_len; Namespace Pulse.Common
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (Prims.list @u0 @x2)))
     ;; def=Pulse.Common.fst(95,10-95,48); use=Pulse.Common.fst(95,10-95,48)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u1
       @x3
       (FStar.List.Tot.Base.map.fuel_instrumented ZFuel @u0 @u1 @x2 @x3 @x4 @x5))
      (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x2 @x5)))
    :pattern
     ((FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u1
       @x3
       (FStar.List.Tot.Base.map.fuel_instrumented ZFuel @u0 @u1 @x2 @x3 @x4 @x5)))
    :qid lemma_Pulse.Common.lemma_map_len))
  :named lemma_Pulse.Common.lemma_map_len))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(142,9-142,13); use=FStar.Tactics.V2.Derived.fst(142,9-142,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___932 () Universe)
; universe local constant
(declare-fun uu___931 () Universe)
; 'a : Type (Type)
(declare-fun x_96dc65a08d1d0e6423646c633d6d52bf_2 () Term)
; binder_x_96dc65a08d1d0e6423646c633d6d52bf_2
;;; Fact-ids: 
(assert
 (! (HasType x_96dc65a08d1d0e6423646c633d6d52bf_2 (Tm_type uu___932))
  :named binder_x_96dc65a08d1d0e6423646c633d6d52bf_2))
; 'b : Type (Type)
(declare-fun x_33018ad858f66441675ae7b3f84e9943_3 () Term)
; binder_x_33018ad858f66441675ae7b3f84e9943_3
;;; Fact-ids: 
(assert
 (! (HasType x_33018ad858f66441675ae7b3f84e9943_3 (Tm_type uu___931))
  :named binder_x_33018ad858f66441675ae7b3f84e9943_3))
; f : _: 'a -> 'b (_: 'a -> 'b)
(declare-fun x_933d635b10365ee92416a9e3d26244d8_4 () Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 (Universe Universe) Term)
; kinding_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,29-101,37); use=Pulse.Common.fst(101,29-101,37)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602))
  :named kinding_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,29-101,37); use=Pulse.Common.fst(101,29-101,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602))
  :named Pulse.Common_pre_typing_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602))
; interpretation_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,29-101,37); use=Pulse.Common.fst(101,29-101,37)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(101,29-101,37); use=Pulse.Common.fst(101,29-101,37)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_96dc65a08d1d0e6423646c633d6d52bf_2)
         (HasType (ApplyTT @x0 @x3) x_33018ad858f66441675ae7b3f84e9943_3))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602))
  :named Pulse.Common_interpretation_Tm_arrow_0b16beab0eff6a8d803ee47308bf7602))
; binder_x_933d635b10365ee92416a9e3d26244d8_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_933d635b10365ee92416a9e3d26244d8_4
   (Tm_arrow_0b16beab0eff6a8d803ee47308bf7602 uu___932 uu___931))
  :named binder_x_933d635b10365ee92416a9e3d26244d8_4))
; xs : Prims.list 'a (Prims.list 'a)
(declare-fun x_788364415237151e3c0b420d18d68517_5 () Term)
; binder_x_788364415237151e3c0b420d18d68517_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_788364415237151e3c0b420d18d68517_5
   (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2))
  :named binder_x_788364415237151e3c0b420d18d68517_5))
; i : i: Prims.nat{i < FStar.List.Tot.Base.length xs} (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
(declare-fun x_f21ec5fac6e300be9922048c8d9d6b70_6 () Term)
(declare-fun Tm_refine_0b1798a75d8c91c6645936a949cf49c4 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,54-101,80); use=Pulse.Common.fst(101,54-101,80)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0b1798a75d8c91c6645936a949cf49c4))
  :named refinement_kinding_Tm_refine_0b1798a75d8c91c6645936a949cf49c4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,54-101,80); use=Pulse.Common.fst(101,54-101,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(101,63-101,78)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_96dc65a08d1d0e6423646c633d6d52bf_2
         x_788364415237151e3c0b420d18d68517_5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 @u2)))
    :qid refinement_interpretation_Tm_refine_0b1798a75d8c91c6645936a949cf49c4))
  :named refinement_interpretation_Tm_refine_0b1798a75d8c91c6645936a949cf49c4))
; haseq for Tm_refine_0b1798a75d8c91c6645936a949cf49c4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,54-101,80); use=Pulse.Common.fst(101,54-101,80)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 @u0))))
    :qid haseqTm_refine_0b1798a75d8c91c6645936a949cf49c4))
  :named haseqTm_refine_0b1798a75d8c91c6645936a949cf49c4))
; binder_x_f21ec5fac6e300be9922048c8d9d6b70_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_f21ec5fac6e300be9922048c8d9d6b70_6
   (Tm_refine_0b1798a75d8c91c6645936a949cf49c4 uu___932))
  :named binder_x_f21ec5fac6e300be9922048c8d9d6b70_6))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Common.lemma_map_index (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.lemma_map_index@tok (Universe Universe) Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_6909dc086e67e6852f35c60e9e0cad37 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,18-105,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6909dc086e67e6852f35c60e9e0cad37))
  :named refinement_kinding_Tm_refine_6909dc086e67e6852f35c60e9e0cad37))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,18-105,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(105,18-105,33)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 x_96dc65a08d1d0e6423646c633d6d52bf_2 @x3)))
      ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,18-105,33)
      ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,18-105,33)
      (or
       ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,18-105,33)
       (Valid
        ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,18-105,33)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_96dc65a08d1d0e6423646c633d6d52bf_2)
         (Prims.list @u2 x_96dc65a08d1d0e6423646c633d6d52bf_2)
         @x3
         x_788364415237151e3c0b420d18d68517_5))
       ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,18-105,33)
       (and
        ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(105,18-105,33)
        (Valid
         ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(105,18-105,33)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_96dc65a08d1d0e6423646c633d6d52bf_2)
          (Prims.list @u2 x_96dc65a08d1d0e6423646c633d6d52bf_2)
          @x3
          x_788364415237151e3c0b420d18d68517_5))
        ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,18-105,33)
        (Valid
         ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,18-105,33)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_f21ec5fac6e300be9922048c8d9d6b70_6))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6909dc086e67e6852f35c60e9e0cad37))
  :named refinement_interpretation_Tm_refine_6909dc086e67e6852f35c60e9e0cad37))
; haseq for Tm_refine_6909dc086e67e6852f35c60e9e0cad37
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,18-105,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 @u0 @x1))))
    :qid haseqTm_refine_6909dc086e67e6852f35c60e9e0cad37))
  :named haseqTm_refine_6909dc086e67e6852f35c60e9e0cad37))
; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     i < FStar.List.Tot.Base.length xs ==>
;     i < FStar.List.Tot.Base.length (FStar.List.Tot.Base.map f xs)) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.List.Tot.Base.index (FStar.List.Tot.Base.map f xs) i ==
;         f (FStar.List.Tot.Base.index xs i) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~((i, xs)._1 = 0) /\ ~(Cons? (i, xs)._2) ==> Prims.l_False) /\
;         (forall (b: Prims.list 'a).
;             (i, xs) == (0, b) ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~((i, xs)._1 = 0) ==>
;           (forall (b: Prims.int) (b: 'a) (b: Prims.list 'a).
;               (i, xs) == (b, b :: b) ==>
;               i - 1 >= 0 /\ i - 1 < FStar.List.Tot.Base.length b /\
;               (b << xs \/ b === xs /\ i - 1 << i) /\
;               (forall (return_val:
;                   i: (i: Prims.nat{i < FStar.List.Tot.Base.length b}){b << xs \/ b === xs /\ i << i})
;                 .
;                   return_val == i - 1 ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.index (FStar.List.Tot.Base.map f b) (i - 1) ==
;                       f (FStar.List.Tot.Base.index b (i - 1)) ==>
;                       k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_index’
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
    ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(103,4-105,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(103,4-105,44)
        (<
         (BoxInt_proj_0 x_f21ec5fac6e300be9922048c8d9d6b70_6)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___932
           x_96dc65a08d1d0e6423646c633d6d52bf_2
           x_788364415237151e3c0b420d18d68517_5))))
       ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(101,55-101,56)
       (or
        label_1
        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(103,4-105,44)
        (<
         (BoxInt_proj_0 x_f21ec5fac6e300be9922048c8d9d6b70_6)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___931
           x_33018ad858f66441675ae7b3f84e9943_3
           (FStar.List.Tot.Base.map
            uu___932
            uu___931
            x_96dc65a08d1d0e6423646c633d6d52bf_2
            x_33018ad858f66441675ae7b3f84e9943_3
            x_933d635b10365ee92416a9e3d26244d8_4
            x_788364415237151e3c0b420d18d68517_5))))))
      :qid @query))
    ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(103,4-105,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(103,4-105,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=Pulse.Common.fst(102,10-102,56); use=Pulse.Common.fst(103,4-105,44)
            (or
             label_3
             ;; def=Pulse.Common.fst(102,10-102,56); use=Pulse.Common.fst(103,4-105,44)
             (=
              (FStar.List.Tot.Base.index
               uu___931
               x_33018ad858f66441675ae7b3f84e9943_3
               (FStar.List.Tot.Base.map
                uu___932
                uu___931
                x_96dc65a08d1d0e6423646c633d6d52bf_2
                x_33018ad858f66441675ae7b3f84e9943_3
                x_933d635b10365ee92416a9e3d26244d8_4
                x_788364415237151e3c0b420d18d68517_5)
               x_f21ec5fac6e300be9922048c8d9d6b70_6)
              (ApplyTT
               x_933d635b10365ee92416a9e3d26244d8_4
               (FStar.List.Tot.Base.index
                uu___932
                x_96dc65a08d1d0e6423646c633d6d52bf_2
                x_788364415237151e3c0b420d18d68517_5
                x_f21ec5fac6e300be9922048c8d9d6b70_6)))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(103,4-105,44)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(103,4-105,44)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(103,4-105,44)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(103,4-105,44)
             (ApplyTT @x0 @x1)))
          :qid @query.2)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(103,4-105,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(103,4-105,44)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(103,4-105,44)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(103,4-105,44)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(103,4-105,44)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(103,4-105,44)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.4)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(103,4-105,44)
          (and
           (implies
            ;; def=Pulse.Common.fst(104,6-105,14); use=Pulse.Common.fst(104,6-105,14)
            (and
             ;; def=Pulse.Common.fst(104,6-104,10); use=Pulse.Common.fst(104,6-104,10)
             (not
              ;; def=Pulse.Common.fst(104,6-104,10); use=Pulse.Common.fst(104,6-104,10)
              (=
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                U_zero
                uu___932
                Prims.int
                (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 uu___932
                 Prims.int
                 (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                 x_f21ec5fac6e300be9922048c8d9d6b70_6
                 x_788364415237151e3c0b420d18d68517_5))
               (BoxInt 0)))
             ;; def=Pulse.Common.fst(105,6-105,14); use=Pulse.Common.fst(105,6-105,14)
             (not
              ;; def=Pulse.Common.fst(105,6-105,14); use=Pulse.Common.fst(105,6-105,14)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___932
                x_96dc65a08d1d0e6423646c633d6d52bf_2
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 uu___932
                 Prims.int
                 (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  uu___932
                  Prims.int
                  (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                  x_f21ec5fac6e300be9922048c8d9d6b70_6
                  x_788364415237151e3c0b420d18d68517_5))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(103,4-105,44)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2))
               ;; def=Pulse.Common.fst(103,10-104,10); use=Pulse.Common.fst(103,10-104,10)
               (=
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 uu___932
                 Prims.int
                 (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                 x_f21ec5fac6e300be9922048c8d9d6b70_6
                 x_788364415237151e3c0b420d18d68517_5)
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 uu___932
                 Prims.int
                 (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                 (BoxInt 0)
                 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(103,4-105,44)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(103,4-105,44)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(103,4-105,44)
                  (ApplyTT @x1 @x3)))
                :qid @query.6)))
             :qid @query.5))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(103,4-105,44)
            (not
             ;; def=Pulse.Common.fst(104,6-104,10); use=Pulse.Common.fst(104,6-104,10)
             (=
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               uu___932
               Prims.int
               (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                uu___932
                Prims.int
                (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                x_f21ec5fac6e300be9922048c8d9d6b70_6
                x_788364415237151e3c0b420d18d68517_5))
              (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(103,4-105,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.int)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(103,4-105,44)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(103,4-105,44)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2))
                      ;; def=Pulse.Common.fst(103,10-105,14); use=Pulse.Common.fst(103,10-105,14)
                      (=
                       (FStar.Pervasives.Native.Mktuple2
                        U_zero
                        uu___932
                        Prims.int
                        (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                        x_f21ec5fac6e300be9922048c8d9d6b70_6
                        x_788364415237151e3c0b420d18d68517_5)
                       (FStar.Pervasives.Native.Mktuple2
                        U_zero
                        uu___932
                        Prims.int
                        (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                        @x2
                        (Prims.Cons uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2 @x3 @x4))))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(103,4-105,44)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(105,39-105,44)
                      (or
                       label_5
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(105,39-105,44)
                       (>=
                        (BoxInt_proj_0
                         (Prims.op_Subtraction x_f21ec5fac6e300be9922048c8d9d6b70_6 (BoxInt 1)))
                        0))
                      ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(105,39-105,44)
                      (or
                       label_6
                       ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(105,39-105,44)
                       (<
                        (BoxInt_proj_0
                         (Prims.op_Subtraction x_f21ec5fac6e300be9922048c8d9d6b70_6 (BoxInt 1)))
                        (BoxInt_proj_0
                         (FStar.List.Tot.Base.length
                          uu___932
                          x_96dc65a08d1d0e6423646c633d6d52bf_2
                          @x4))))
                      ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,39-105,44)
                      (or
                       label_7
                       ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,39-105,44)
                       (Valid
                        ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,39-105,44)
                        (Prims.precedes
                         uu___932
                         uu___932
                         (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                         (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                         @x4
                         x_788364415237151e3c0b420d18d68517_5))
                       ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(105,39-105,44)
                       (and
                        ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(105,39-105,44)
                        (Valid
                         ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(105,39-105,44)
                         (Prims.op_Equals_Equals_Equals
                          uu___932
                          (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                          (Prims.list uu___932 x_96dc65a08d1d0e6423646c633d6d52bf_2)
                          @x4
                          x_788364415237151e3c0b420d18d68517_5))
                        ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,39-105,44)
                        (Valid
                         ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(105,39-105,44)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.nat
                          Prims.nat
                          (Prims.op_Subtraction x_f21ec5fac6e300be9922048c8d9d6b70_6 (BoxInt 1))
                          x_f21ec5fac6e300be9922048c8d9d6b70_6))))
                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(103,4-105,44)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Tm_refine_6909dc086e67e6852f35c60e9e0cad37 uu___932 @x4))
                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(103,4-105,44)
                          (=
                           @x5
                           (Prims.op_Subtraction x_f21ec5fac6e300be9922048c8d9d6b70_6 (BoxInt 1))))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(105,18-105,33)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=Pulse.Common.fst(102,10-102,56); use=Pulse.Common.fst(105,18-105,33)
                             (=
                              (FStar.List.Tot.Base.index
                               uu___931
                               x_33018ad858f66441675ae7b3f84e9943_3
                               (FStar.List.Tot.Base.map
                                uu___932
                                uu___931
                                x_96dc65a08d1d0e6423646c633d6d52bf_2
                                x_33018ad858f66441675ae7b3f84e9943_3
                                x_933d635b10365ee92416a9e3d26244d8_4
                                @x4)
                               (Prims.op_Subtraction x_f21ec5fac6e300be9922048c8d9d6b70_6 (BoxInt 1)))
                              (ApplyTT
                               x_933d635b10365ee92416a9e3d26244d8_4
                               (FStar.List.Tot.Base.index
                                uu___932
                                x_96dc65a08d1d0e6423646c633d6d52bf_2
                                @x4
                                (Prims.op_Subtraction
                                 x_f21ec5fac6e300be9922048c8d9d6b70_6
                                 (BoxInt 1))))))
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(105,18-105,33)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(105,18-105,33)
                             (ApplyTT @x1 @x6)))
                           :qid @query.11)))
                        :qid @query.10))))
                    :qid @query.9)))
                 :qid @query.8)))
              :qid @query.7)))))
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

; QUERY ID: (Pulse.Common.lemma_map_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___932 () Universe)
; universe local constant
(declare-fun uu___931 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_805f6f38e1c1309078c611fa1e5d6871 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(101,40-105,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named refinement_kinding_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(101,40-105,44)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(101,63-101,78)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))
      ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(101,40-105,44)
      ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(101,40-105,44)
      (or
       ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(103,4-105,44)
       (Valid
        ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(103,4-105,44)
        (Prims.precedes @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x5) @x4 @x6))
       ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(101,40-105,44)
       (and
        ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(101,40-101,42)
        (Valid
         ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(101,40-101,42)
         (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x5) @x4 @x6))
        ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(103,4-105,44)
        (Valid
         ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(103,4-105,44)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
  :named refinement_interpretation_Tm_refine_805f6f38e1c1309078c611fa1e5d6871))
; haseq for Tm_refine_805f6f38e1c1309078c611fa1e5d6871
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(101,40-105,44)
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


; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> 'b)) (xs: Prims.list 'a)
;   (i: Prims.nat{i < FStar.List.Tot.Base.length xs}) ('a: Type) ('b: Type) (f: (_: 'a -> 'b))
;   (xs: Prims.list 'a)
;   (i: (i: Prims.nat{i < FStar.List.Tot.Base.length xs}){xs << xs \/ xs === xs /\ i << i})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (i < FStar.List.Tot.Base.length xs /\ (xs << xs \/ xs === xs /\ i << i) ==>
;     i < FStar.List.Tot.Base.length (FStar.List.Tot.Base.map f xs)) /\
;   (forall (any_result:
;       i: (i: Prims.nat{i < FStar.List.Tot.Base.length xs}){xs << xs \/ xs === xs /\ i << i}).
;       i == any_result ==>
;       (forall (any_result: 'b).
;           FStar.List.Tot.Base.index (FStar.List.Tot.Base.map f xs) i == any_result ==>
;           i < FStar.List.Tot.Base.length xs /\ (xs << xs \/ xs === xs /\ i << i) ==>
;           i < FStar.List.Tot.Base.length xs))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_index’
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
   ;; def=Pulse.Common.fst(101,0-105,44); use=Pulse.Common.fst(101,0-105,44)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___932))
       (HasType @x1 (Tm_type uu___931))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___932 uu___931))
       (HasType @x3 (Prims.list uu___932 @x0))
       (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___932 @x0 @x3))
       (HasType @x5 (Tm_type uu___932))
       (HasType @x6 (Tm_type uu___931))
       (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 uu___932 uu___931))
       (HasType @x8 (Prims.list uu___932 @x5))
       (HasType @x9 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___932 @x5 @x8 @x0 @x3 @x4))
       (HasType @x10 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(102,10-102,56)
      (and
       (implies
        ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,32-102,33)
        (and
         ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(102,32-102,33)
         (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___932 @x5 @x8)))
         ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,32-102,33)
         ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,32-102,33)
         (or
          ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,32-102,33)
          (Valid
           ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,32-102,33)
           (Prims.precedes
            uu___932
            uu___932
            (Prims.list uu___932 @x5)
            (Prims.list uu___932 @x0)
            @x8
            @x3))
          ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,32-102,33)
          (and
           ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(102,32-102,33)
           (Valid
            ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(102,32-102,33)
            (Prims.op_Equals_Equals_Equals
             uu___932
             (Prims.list uu___932 @x5)
             (Prims.list uu___932 @x0)
             @x8
             @x3))
           ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,32-102,33)
           (Valid
            ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,32-102,33)
            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x9 @x4)))))
        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(102,32-102,33)
        (or
         label_1
         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(102,32-102,33)
         (<
          (BoxInt_proj_0 @x9)
          (BoxInt_proj_0
           (FStar.List.Tot.Base.length
            uu___931
            @x6
            (FStar.List.Tot.Base.map uu___932 uu___931 @x5 @x6 @x7 @x8))))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(102,10-102,56)
       (forall ((@x11 Term))
        (! (implies
          (and
           (HasType @x11 (Tm_refine_805f6f38e1c1309078c611fa1e5d6871 uu___932 @x5 @x8 @x0 @x3 @x4))
           ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=Pulse.Common.fst(102,10-102,56)
           (= @x9 @x11))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(102,10-102,56)
          (forall ((@x12 Term))
           (! (implies
             (and
              (HasType @x12 @x6)
              ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(102,10-102,56)
              (=
               (FStar.List.Tot.Base.index
                uu___931
                @x6
                (FStar.List.Tot.Base.map uu___932 uu___931 @x5 @x6 @x7 @x8)
                @x9)
               @x12)
              ;; def=Pulse.Common.fst(101,63-101,78); use=Pulse.Common.fst(102,53-102,54)
              (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___932 @x5 @x8)))
              ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,53-102,54)
              ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,53-102,54)
              (or
               ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,53-102,54)
               (Valid
                ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,53-102,54)
                (Prims.precedes
                 uu___932
                 uu___932
                 (Prims.list uu___932 @x5)
                 (Prims.list uu___932 @x0)
                 @x8
                 @x3))
               ;; def=Pulse.Common.fst(101,40-105,44); use=Pulse.Common.fst(102,53-102,54)
               (and
                ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(102,53-102,54)
                (Valid
                 ;; def=Pulse.Common.fst(101,40-101,42); use=Pulse.Common.fst(102,53-102,54)
                 (Prims.op_Equals_Equals_Equals
                  uu___932
                  (Prims.list uu___932 @x5)
                  (Prims.list uu___932 @x0)
                  @x8
                  @x3))
                ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,53-102,54)
                (Valid
                 ;; def=Pulse.Common.fst(103,4-105,44); use=Pulse.Common.fst(102,53-102,54)
                 (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x9 @x4)))))
             ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(102,53-102,54)
             (or
              label_2
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(102,53-102,54)
              (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___932 @x5 @x8)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.lemma_map_index, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Common.map_opt (Universe Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Common.map_opt.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_fa790434ecd17e8b872169c83aa312bf
 (Term Universe Fuel Universe Term Term Term)
 Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5)
     (Pulse.Common.map_opt.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_correspondence_Pulse.Common.map_opt.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Common.map_opt.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Common.map_opt.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6)
     (Pulse.Common.map_opt.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6))
    :pattern ((Pulse.Common.map_opt.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6))
    :qid @fuel_irrelevance_Pulse.Common.map_opt.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Common.map_opt.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Common.map_opt
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u1 @x4 @u2))
      (HasType @x6 (Prims.list @u2 @x3)))
     (=
      (Pulse.Common.map_opt.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6)
      (let ((@lb7 @x6))
       (ite
        (is-Prims.Nil @lb7)
        (FStar.Pervasives.Native.Some @u1 (Prims.list @u1 @x4) (Prims.Nil @u1 @x4))
        (ite
         (is-Prims.Cons @lb7)
         (Pulse.Common.op_let_Question
          @u1
          @u1
          @x4
          (Prims.list @u1 @x4)
          (ApplyTT @x5 (Prims.Cons_@hd @lb7))
          (Tm_abs_fa790434ecd17e8b872169c83aa312bf @x4 @u1 @u0 @u2 @x3 @x5 @lb7))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Common.map_opt.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6))
    :qid equation_with_fuel_Pulse.Common.map_opt.fuel_instrumented))
  :named equation_with_fuel_Pulse.Common.map_opt.fuel_instrumented))
; interpretation_Tm_abs_fa790434ecd17e8b872169c83aa312bf
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(67,4-68,16); use=Pulse.Common.fst(67,4-68,16)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Fuel) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_fa790434ecd17e8b872169c83aa312bf @x1 @u2 @u3 @u4 @x5 @x6 @x7) @x0)
     (Pulse.Common.op_let_Question
      @u2
      @u2
      (Prims.list @u2 @x1)
      (Prims.list @u2 @x1)
      (Pulse.Common.map_opt.fuel_instrumented @u3 @u2 @u4 @x5 @x1 @x6 (Prims.Cons_@tl @x7))
      (Tm_abs_0a59274a24394750f23023a6915ae507 @u2 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_fa790434ecd17e8b872169c83aa312bf @x1 @u2 @u3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_fa790434ecd17e8b872169c83aa312bf))
  :named interpretation_Tm_abs_fa790434ecd17e8b872169c83aa312bf))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x3 @u1 @x4 @u2))
      (HasType @x6 (Prims.list @u2 @x3)))
     (HasType
      (Pulse.Common.map_opt.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.option @u1 (Prims.list @u1 @x4))))
    :pattern ((Pulse.Common.map_opt.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid token_correspondence_Pulse.Common.map_opt.fuel_instrumented))
  :named token_correspondence_Pulse.Common.map_opt.fuel_instrumented))
; free var typing
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(63,8-63,15); use=Pulse.Common.fst(63,8-63,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x2 @u0 @x3 @u1))
      (HasType @x5 (Prims.list @u1 @x2)))
     (HasType
      (Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.option @u0 (Prims.list @u0 @x3))))
    :pattern ((Pulse.Common.map_opt @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Common.map_opt))
  :named typing_Pulse.Common.map_opt))
; typing_Tm_abs_fa790434ecd17e8b872169c83aa312bf
;;; Fact-ids: Name Pulse.Common.map_opt; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(67,4-68,16); use=Pulse.Common.fst(67,4-68,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Fuel) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_fa790434ecd17e8b872169c83aa312bf @x0 @u1 @u2 @u3 @x4 @x5 @x6)
     (Tm_arrow_5448a7501dfad1351de4df7797963963 @x0 @u1))
    :pattern ((Tm_abs_fa790434ecd17e8b872169c83aa312bf @x0 @u1 @u2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_fa790434ecd17e8b872169c83aa312bf))
  :named typing_Tm_abs_fa790434ecd17e8b872169c83aa312bf))
(push) ;; push{1
; universe local constant
(declare-fun uu___954 () Universe)
; universe local constant
(declare-fun uu___953 () Universe)
; 'a : Type (Type)
(declare-fun x_64e09760902d9868c47a97267c31065a_2 () Term)
; binder_x_64e09760902d9868c47a97267c31065a_2
;;; Fact-ids: 
(assert
 (! (HasType x_64e09760902d9868c47a97267c31065a_2 (Tm_type uu___954))
  :named binder_x_64e09760902d9868c47a97267c31065a_2))
; 'b : Type (Type)
(declare-fun x_a48facf1182114e6abfdbdfacdf40bd4_3 () Term)
; binder_x_a48facf1182114e6abfdbdfacdf40bd4_3
;;; Fact-ids: 
(assert
 (! (HasType x_a48facf1182114e6abfdbdfacdf40bd4_3 (Tm_type uu___953))
  :named binder_x_a48facf1182114e6abfdbdfacdf40bd4_3))
; f : _: 'a -> FStar.Pervasives.Native.option 'b (_: 'a -> FStar.Pervasives.Native.option 'b)
(declare-fun x_660d28ff622bd9bf3f00269cb57e388b_4 () Term)
; _: 'a -> option 'b
(declare-fun Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 (Universe Universe) Term)
; kinding_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(107,34-107,49); use=Pulse.Common.fst(107,34-107,49)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105))
  :named kinding_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(107,34-107,49); use=Pulse.Common.fst(107,34-107,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 @u2 @u3)))
    :qid Pulse.Common_pre_typing_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105))
  :named Pulse.Common_pre_typing_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105))
; interpretation_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(107,34-107,49); use=Pulse.Common.fst(107,34-107,49)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 @u1 @u2))
     (and
      ;; def=Pulse.Common.fst(107,34-107,49); use=Pulse.Common.fst(107,34-107,49)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_64e09760902d9868c47a97267c31065a_2)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option @u1 x_a48facf1182114e6abfdbdfacdf40bd4_3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Common_interpretation_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 @u1 @u2)))
    :qid Pulse.Common_interpretation_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105))
  :named Pulse.Common_interpretation_Tm_arrow_742e0e924c6e9c0ac4f9396f93409105))
; binder_x_660d28ff622bd9bf3f00269cb57e388b_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_660d28ff622bd9bf3f00269cb57e388b_4
   (Tm_arrow_742e0e924c6e9c0ac4f9396f93409105 uu___953 uu___954))
  :named binder_x_660d28ff622bd9bf3f00269cb57e388b_4))
; xs : Prims.list 'a (Prims.list 'a)
(declare-fun x_16606094de36c0d0cc0bad3dc7aff78b_5 () Term)
; binder_x_16606094de36c0d0cc0bad3dc7aff78b_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_16606094de36c0d0cc0bad3dc7aff78b_5
   (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2))
  :named binder_x_16606094de36c0d0cc0bad3dc7aff78b_5))
; ys : Prims.list 'b (Prims.list 'b)
(declare-fun x_68f703db653a1e04b60d8e045ba25849_6 () Term)
; binder_x_68f703db653a1e04b60d8e045ba25849_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_68f703db653a1e04b60d8e045ba25849_6
   (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3))
  :named binder_x_68f703db653a1e04b60d8e045ba25849_6))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Common.__lemma_map_opt_lenx (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.__lemma_map_opt_lenx@tok (Universe Universe) Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   Pulse.Common.map_opt f xs == FStar.Pervasives.Native.Some ys /\
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.length xs == FStar.List.Tot.Base.length ys ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       ((xs, ys) == ([], []) ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? (xs, ys)._1 && Nil? (xs, ys)._2) ==>
;         (forall (b: 'a) (b: Prims.list 'a) (b: 'b) (b: Prims.list 'b).
;             (xs, ys) == (b :: b, b :: b) ==>
;             (b << xs \/ b === xs /\ b << ys) /\
;             (forall (any_result: Prims.list 'b).
;                 b == any_result ==>
;                 Pulse.Common.map_opt f b == FStar.Pervasives.Native.Some b /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.List.Tot.Base.length b == FStar.List.Tot.Base.length b ==> k pure_result))
;         ) /\
;         (~(Cons? (xs, ys)._1 && Cons? (xs, ys)._2) ==>
;           (forall (b: Prims.list 'a & Prims.list 'b). (xs, ys) == b ==> Prims.l_False))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __lemma_map_opt_lenx’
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
   ;; def=Pulse.Common.fst(110,4-114,23); use=Pulse.Common.fst(110,4-114,23)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Common.fst(108,20-108,43); use=Pulse.Common.fst(110,4-114,23)
       (=
        (Pulse.Common.map_opt
         uu___953
         uu___954
         x_64e09760902d9868c47a97267c31065a_2
         x_a48facf1182114e6abfdbdfacdf40bd4_3
         x_660d28ff622bd9bf3f00269cb57e388b_4
         x_16606094de36c0d0cc0bad3dc7aff78b_5)
        (FStar.Pervasives.Native.Some
         uu___953
         (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
         x_68f703db653a1e04b60d8e045ba25849_6))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(110,4-114,23)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Common.fst(109,19-109,45); use=Pulse.Common.fst(110,4-114,23)
           (or
            label_2
            ;; def=Pulse.Common.fst(109,19-109,45); use=Pulse.Common.fst(110,4-114,23)
            (=
             (FStar.List.Tot.Base.length
              uu___954
              x_64e09760902d9868c47a97267c31065a_2
              x_16606094de36c0d0cc0bad3dc7aff78b_5)
             (FStar.List.Tot.Base.length
              uu___953
              x_a48facf1182114e6abfdbdfacdf40bd4_3
              x_68f703db653a1e04b60d8e045ba25849_6))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(110,4-114,23)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(110,4-114,23)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(110,4-114,23)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(110,4-114,23)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(110,4-114,23)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(110,4-114,23)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(110,4-114,23)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(110,4-114,23)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(110,4-114,23)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(110,4-114,23)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.Common.fst(110,4-114,23)
         (and
          (implies
           ;; def=Pulse.Common.fst(110,10-111,12); use=Pulse.Common.fst(110,10-111,12)
           (=
            (FStar.Pervasives.Native.Mktuple2
             uu___954
             uu___953
             (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
             (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
             x_16606094de36c0d0cc0bad3dc7aff78b_5
             x_68f703db653a1e04b60d8e045ba25849_6)
            (FStar.Pervasives.Native.Mktuple2
             uu___954
             uu___953
             (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
             (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
             (Prims.Nil uu___954 x_64e09760902d9868c47a97267c31065a_2)
             (Prims.Nil uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(110,4-114,23)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(110,4-114,23)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(110,4-114,23)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(110,4-114,23)
           (not
            ;; def=Pulse.Common.fst(111,6-111,12); use=Pulse.Common.fst(111,6-111,12)
            (and
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___954
               x_64e09760902d9868c47a97267c31065a_2
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___954
                uu___953
                (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                (FStar.Pervasives.Native.Mktuple2
                 uu___954
                 uu___953
                 (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                 (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                 x_16606094de36c0d0cc0bad3dc7aff78b_5
                 x_68f703db653a1e04b60d8e045ba25849_6))))
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___953
               x_a48facf1182114e6abfdbdfacdf40bd4_3
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___954
                uu___953
                (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                (FStar.Pervasives.Native.Mktuple2
                 uu___954
                 uu___953
                 (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                 (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                 x_16606094de36c0d0cc0bad3dc7aff78b_5
                 x_68f703db653a1e04b60d8e045ba25849_6))))))
           ;; def=Prims.fst(355,2-355,39); use=Pulse.Common.fst(110,4-114,23)
           (and
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(110,4-114,23)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_64e09760902d9868c47a97267c31065a_2)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(110,4-114,23)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2))
                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(110,4-114,23)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(110,4-114,23)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3))
                         ;; def=Pulse.Common.fst(110,10-112,18); use=Pulse.Common.fst(110,10-112,18)
                         (=
                          (FStar.Pervasives.Native.Mktuple2
                           uu___954
                           uu___953
                           (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                           (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                           x_16606094de36c0d0cc0bad3dc7aff78b_5
                           x_68f703db653a1e04b60d8e045ba25849_6)
                          (FStar.Pervasives.Native.Mktuple2
                           uu___954
                           uu___953
                           (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                           (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                           (Prims.Cons uu___954 x_64e09760902d9868c47a97267c31065a_2 @x2 @x3)
                           (Prims.Cons uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3 @x4 @x5))))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(110,4-114,23)
                        (and
                         ;; def=Pulse.Common.fst(107,52-114,23); use=Pulse.Common.fst(113,32-113,34)
                         (or
                          label_3
                          ;; def=Pulse.Common.fst(110,4-114,23); use=Pulse.Common.fst(113,32-113,34)
                          (Valid
                           ;; def=Pulse.Common.fst(110,4-114,23); use=Pulse.Common.fst(113,32-113,34)
                           (Prims.precedes
                            uu___954
                            uu___954
                            (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                            (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                            @x3
                            x_16606094de36c0d0cc0bad3dc7aff78b_5))
                          ;; def=Pulse.Common.fst(107,52-114,23); use=Pulse.Common.fst(113,32-113,34)
                          (and
                           ;; def=Pulse.Common.fst(107,52-107,54); use=Pulse.Common.fst(113,32-113,34)
                           (Valid
                            ;; def=Pulse.Common.fst(107,52-107,54); use=Pulse.Common.fst(113,32-113,34)
                            (Prims.op_Equals_Equals_Equals
                             uu___954
                             (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                             (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                             @x3
                             x_16606094de36c0d0cc0bad3dc7aff78b_5))
                           ;; def=Pulse.Common.fst(110,4-114,23); use=Pulse.Common.fst(113,32-113,34)
                           (Valid
                            ;; def=Pulse.Common.fst(110,4-114,23); use=Pulse.Common.fst(113,32-113,34)
                            (Prims.precedes
                             uu___953
                             uu___953
                             (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                             (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                             @x5
                             x_68f703db653a1e04b60d8e045ba25849_6))))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(110,4-114,23)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3))
                             ;; def=Pulse.Common.fst(107,67-112,18); use=Pulse.Common.fst(110,4-114,23)
                             (= @x5 @x6))
                            ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(113,6-113,26)
                            (and
                             ;; def=Pulse.Common.fst(108,20-108,43); use=Pulse.Common.fst(113,6-113,26)
                             (or
                              label_4
                              ;; def=Pulse.Common.fst(108,20-108,43); use=Pulse.Common.fst(113,6-113,26)
                              (=
                               (Pulse.Common.map_opt
                                uu___953
                                uu___954
                                x_64e09760902d9868c47a97267c31065a_2
                                x_a48facf1182114e6abfdbdfacdf40bd4_3
                                x_660d28ff622bd9bf3f00269cb57e388b_4
                                @x3)
                               (FStar.Pervasives.Native.Some
                                uu___953
                                (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                                @x5)))
                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(113,6-113,26)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 Prims.unit)
                                 ;; def=Pulse.Common.fst(109,19-109,45); use=Pulse.Common.fst(113,6-113,26)
                                 (=
                                  (FStar.List.Tot.Base.length
                                   uu___954
                                   x_64e09760902d9868c47a97267c31065a_2
                                   @x3)
                                  (FStar.List.Tot.Base.length
                                   uu___953
                                   x_a48facf1182114e6abfdbdfacdf40bd4_3
                                   @x5)))
                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(113,6-113,26)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(113,6-113,26)
                                 (ApplyTT @x1 @x7)))
                               :qid @query.10))))
                           :qid @query.9))))
                       :qid @query.8)))
                    :qid @query.7)))
                 :qid @query.6)))
              :qid @query.5))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(110,4-114,23)
             (not
              ;; def=Pulse.Common.fst(112,6-112,18); use=Pulse.Common.fst(112,6-112,18)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___954
                 x_64e09760902d9868c47a97267c31065a_2
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___954
                  uu___953
                  (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                  (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___954
                   uu___953
                   (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                   (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                   x_16606094de36c0d0cc0bad3dc7aff78b_5
                   x_68f703db653a1e04b60d8e045ba25849_6))))
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___953
                 x_a48facf1182114e6abfdbdfacdf40bd4_3
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___954
                  uu___953
                  (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                  (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___954
                   uu___953
                   (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                   (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                   x_16606094de36c0d0cc0bad3dc7aff78b_5
                   x_68f703db653a1e04b60d8e045ba25849_6))))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(110,4-114,23)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType
                  @x2
                  (FStar.Pervasives.Native.tuple2
                   uu___954
                   uu___953
                   (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                   (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)))
                 ;; def=Pulse.Common.fst(110,10-114,7); use=Pulse.Common.fst(110,10-114,7)
                 (=
                  (FStar.Pervasives.Native.Mktuple2
                   uu___954
                   uu___953
                   (Prims.list uu___954 x_64e09760902d9868c47a97267c31065a_2)
                   (Prims.list uu___953 x_a48facf1182114e6abfdbdfacdf40bd4_3)
                   x_16606094de36c0d0cc0bad3dc7aff78b_5
                   x_68f703db653a1e04b60d8e045ba25849_6)
                  @x2))
                label_5)
               :qid @query.11)))))))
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

; QUERY ID: (Pulse.Common.__lemma_map_opt_lenx, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___349 () Universe)
; universe local constant
(declare-fun uu___350 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.Pervasives.Native.option 'b)) (xs: Prims.list 'a).
;   (forall (_: Prims.squash (Some? (Pulse.Common.map_opt f xs))).
;       (* - Could not prove post-condition *) Some? (Pulse.Common.map_opt f xs)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Some? (Pulse.Common.map_opt f xs) /\
;       (forall (pure_result: Prims.unit).
;           FStar.List.Tot.Base.length xs == FStar.List.Tot.Base.length (Pulse.Common.map_opt f xs).v ==>
;           p pure_result) ==>
;       (forall (b: FStar.Pervasives.Native.option (Prims.list 'b)).
;           Pulse.Common.map_opt f xs == b ==>
;           (~(Some? b) ==> Prims.l_False) /\
;           (forall (b: Prims.list 'b).
;               b == FStar.Pervasives.Native.Some b ==>
;               Pulse.Common.map_opt f xs == FStar.Pervasives.Native.Some b /\
;               (forall (pure_result: Prims.unit).
;                   FStar.List.Tot.Base.length xs == FStar.List.Tot.Base.length b ==> p pure_result)))
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_map_opt_lenx’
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
       (HasType @x0 (Tm_type uu___349))
       (HasType @x1 (Tm_type uu___350))
       (HasType @x2 (Tm_arrow_e4b9890e8764a53adb2dc3f973dbc54d @x0 uu___350 @x1 uu___349))
       (HasType @x3 (Prims.list uu___349 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Common.fst(120,3-121,32); use=Pulse.Common.fst(120,3-121,32)
       (forall ((@x4 Term))
        (! (implies
          (HasType
           @x4
           (Prims.squash
            (Prims.b2t
             (FStar.Pervasives.Native.uu___is_Some
              uu___350
              (Prims.list uu___350 @x1)
              (Pulse.Common.map_opt uu___350 uu___349 @x0 @x1 @x2 @x3)))))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(118,52-118,66)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(120,3-121,32)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___350
             (Prims.list uu___350 @x1)
             (Pulse.Common.map_opt uu___350 uu___349 @x0 @x1 @x2 @x3)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Common.fst(117,20-117,40); use=Pulse.Common.fst(120,3-121,32)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___350
             (Prims.list uu___350 @x1)
             (Pulse.Common.map_opt uu___350 uu___349 @x0 @x1 @x2 @x3)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(120,3-121,32)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Common.fst(118,19-118,67); use=Pulse.Common.fst(120,3-121,32)
               (or
                label_3
                ;; def=Pulse.Common.fst(118,19-118,67); use=Pulse.Common.fst(120,3-121,32)
                (=
                 (FStar.List.Tot.Base.length uu___349 @x0 @x3)
                 (FStar.List.Tot.Base.length
                  uu___350
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___350
                   (Prims.list uu___350 @x1)
                   (Pulse.Common.map_opt uu___350 uu___349 @x0 @x1 @x2 @x3))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(120,3-121,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(120,3-121,32)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(120,3-121,32)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(120,3-121,32)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(120,3-121,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (FStar.Pervasives.Native.option uu___350 (Prims.list uu___350 @x1)))
              ;; def=Pulse.Common.fst(120,8-120,30); use=Pulse.Common.fst(120,8-120,30)
              (= (Pulse.Common.map_opt uu___350 uu___349 @x0 @x1 @x2 @x3) @x5))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(120,3-121,32)
             (and
              (implies
               ;; def=Pulse.Common.fst(120,8-120,15); use=Pulse.Common.fst(120,8-120,15)
               (not
                ;; def=Pulse.Common.fst(120,8-120,15); use=Pulse.Common.fst(120,8-120,15)
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some uu___350 (Prims.list uu___350 @x1) @x5)))
               label_4)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(120,3-121,32)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Prims.list uu___350 @x1))
                  ;; def=Pulse.Common.fst(120,8-120,15); use=Pulse.Common.fst(120,8-120,15)
                  (= @x5 (FStar.Pervasives.Native.Some uu___350 (Prims.list uu___350 @x1) @x6)))
                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(121,4-121,24)
                 (and
                  ;; def=Pulse.Common.fst(108,20-108,43); use=Pulse.Common.fst(121,4-121,24)
                  (or
                   label_5
                   ;; def=Pulse.Common.fst(108,20-108,43); use=Pulse.Common.fst(121,4-121,24)
                   (=
                    (Pulse.Common.map_opt uu___350 uu___349 @x0 @x1 @x2 @x3)
                    (FStar.Pervasives.Native.Some uu___350 (Prims.list uu___350 @x1) @x6)))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(121,4-121,24)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.unit)
                      ;; def=Pulse.Common.fst(109,19-109,45); use=Pulse.Common.fst(121,4-121,24)
                      (=
                       (FStar.List.Tot.Base.length uu___349 @x0 @x3)
                       (FStar.List.Tot.Base.length uu___350 @x1 @x6)))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(121,4-121,24)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(121,4-121,24)
                      (ApplyTT @x4 @x7)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.4)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.lemma_map_opt_lenx, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Common.lemma_map_opt_dec_len
;;; Fact-ids: Name Pulse.Common.lemma_map_opt_dec_len; Namespace Pulse.Common
(assert
 (! (forall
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x5)
      (HasType @x7 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u2 @x3 @x5 @x6 @u1 @x4))
      (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u2 @x3 @x5 @x6))
      ;; def=Pulse.Common.fst(87,20-87,50); use=Pulse.Common.fst(87,20-87,50)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u1
        (Prims.list @u1 @x4)
        (Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
     ;; def=Pulse.Common.fst(88,19-88,77); use=Pulse.Common.fst(88,19-88,77)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u1
       @x4
       (FStar.Pervasives.Native.__proj__Some__item__v
        @u1
        (Prims.list @u1 @x4)
        (Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x3 @x8)))
    :pattern
     ((Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid lemma_Pulse.Common.lemma_map_opt_dec_len))
  :named lemma_Pulse.Common.lemma_map_opt_dec_len))
(push) ;; push{1
; universe local constant
(declare-fun uu___1162 () Universe)
; universe local constant
(declare-fun uu___1161 () Universe)
; universe local constant
(declare-fun uu___1160 () Universe)
; 'a : Type (Type)
(declare-fun x_03c894a4d5fad1f7ac0eddd314f2d4c7_3 () Term)
; binder_x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
;;; Fact-ids: 
(assert
 (! (HasType x_03c894a4d5fad1f7ac0eddd314f2d4c7_3 (Tm_type uu___1162))
  :named binder_x_03c894a4d5fad1f7ac0eddd314f2d4c7_3))
; 'b : Type (Type)
(declare-fun x_44487f353f8afbcd2280dfcd4123e413_4 () Term)
; binder_x_44487f353f8afbcd2280dfcd4123e413_4
;;; Fact-ids: 
(assert
 (! (HasType x_44487f353f8afbcd2280dfcd4123e413_4 (Tm_type uu___1161))
  :named binder_x_44487f353f8afbcd2280dfcd4123e413_4))
; 'z : Type (Type)
(declare-fun x_d92439284dc52e77032fce2def5a664f_5 () Term)
; binder_x_d92439284dc52e77032fce2def5a664f_5
;;; Fact-ids: 
(assert
 (! (HasType x_d92439284dc52e77032fce2def5a664f_5 (Tm_type uu___1160))
  :named binder_x_d92439284dc52e77032fce2def5a664f_5))
; top : 'z ('z)
(declare-fun x_4f0e7cf94cf00e98f38e600857676c3b_6 () Term)
; binder_x_4f0e7cf94cf00e98f38e600857676c3b_6
;;; Fact-ids: 
(assert
 (! (HasType x_4f0e7cf94cf00e98f38e600857676c3b_6 x_d92439284dc52e77032fce2def5a664f_5)
  :named binder_x_4f0e7cf94cf00e98f38e600857676c3b_6))
; f : x: 'a{x << top} -> FStar.Pervasives.Native.option 'b (x: 'a{x << top} -> FStar.Pervasives.Native.option 'b)
(declare-fun x_652c49c4b43ce02cf0b38cdd0b8a09c0_7 () Term)
(declare-fun Tm_refine_20360026583488d460afbb4b411681dc (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,47-123,63); use=Pulse.Common.fst(123,47-123,63)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_20360026583488d460afbb4b411681dc @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_20360026583488d460afbb4b411681dc @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_20360026583488d460afbb4b411681dc))
  :named refinement_kinding_Tm_refine_20360026583488d460afbb4b411681dc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,47-123,63); use=Pulse.Common.fst(123,47-123,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_20360026583488d460afbb4b411681dc @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
      ;; def=Pulse.Common.fst(123,53-123,61); use=Pulse.Common.fst(123,53-123,61)
      (Valid
       ;; def=Pulse.Common.fst(123,53-123,61); use=Pulse.Common.fst(123,53-123,61)
       (Prims.precedes
        @u2
        @u3
        x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
        x_d92439284dc52e77032fce2def5a664f_5
        @x1
        x_4f0e7cf94cf00e98f38e600857676c3b_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_20360026583488d460afbb4b411681dc @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_20360026583488d460afbb4b411681dc))
  :named refinement_interpretation_Tm_refine_20360026583488d460afbb4b411681dc))
; haseq for Tm_refine_20360026583488d460afbb4b411681dc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,47-123,63); use=Pulse.Common.fst(123,47-123,63)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_20360026583488d460afbb4b411681dc @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_20360026583488d460afbb4b411681dc @u0 @u1))))
    :qid haseqTm_refine_20360026583488d460afbb4b411681dc))
  :named haseqTm_refine_20360026583488d460afbb4b411681dc))
; x: 'a{x << top} -> option 'b
(declare-fun Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 (Universe Universe Universe) Term)
; kinding_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,47-123,76); use=Pulse.Common.fst(123,47-123,76)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09))
  :named kinding_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,47-123,76); use=Pulse.Common.fst(123,47-123,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09))
  :named Pulse.Common_pre_typing_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09))
; interpretation_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,47-123,76); use=Pulse.Common.fst(123,47-123,76)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(123,47-123,76); use=Pulse.Common.fst(123,47-123,76)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_20360026583488d460afbb4b411681dc @u1 @u2))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.Pervasives.Native.option @u3 x_44487f353f8afbcd2280dfcd4123e413_4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09))
  :named Pulse.Common_interpretation_Tm_arrow_9df0bde05345b43ae5c635ef21a24f09))
; binder_x_652c49c4b43ce02cf0b38cdd0b8a09c0_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_652c49c4b43ce02cf0b38cdd0b8a09c0_7
   (Tm_arrow_9df0bde05345b43ae5c635ef21a24f09 uu___1162 uu___1160 uu___1161))
  :named binder_x_652c49c4b43ce02cf0b38cdd0b8a09c0_7))
; xs : xs: Prims.list 'a {xs << top} (xs: Prims.list 'a {xs << top})
(declare-fun x_018679d4c80a3b39849bab1bfaf1ca97_8 () Term)
(declare-fun Tm_refine_046b5b4aef6f21736110c92379a77cec (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,78-123,103); use=Pulse.Common.fst(123,78-123,103)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_046b5b4aef6f21736110c92379a77cec @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_046b5b4aef6f21736110c92379a77cec @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_046b5b4aef6f21736110c92379a77cec))
  :named refinement_kinding_Tm_refine_046b5b4aef6f21736110c92379a77cec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,78-123,103); use=Pulse.Common.fst(123,78-123,103)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_046b5b4aef6f21736110c92379a77cec @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3))
      ;; def=Pulse.Common.fst(123,92-123,101); use=Pulse.Common.fst(123,92-123,101)
      (Valid
       ;; def=Pulse.Common.fst(123,92-123,101); use=Pulse.Common.fst(123,92-123,101)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
        x_d92439284dc52e77032fce2def5a664f_5
        @x1
        x_4f0e7cf94cf00e98f38e600857676c3b_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_046b5b4aef6f21736110c92379a77cec @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_046b5b4aef6f21736110c92379a77cec))
  :named refinement_interpretation_Tm_refine_046b5b4aef6f21736110c92379a77cec))
; haseq for Tm_refine_046b5b4aef6f21736110c92379a77cec
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(123,78-123,103); use=Pulse.Common.fst(123,78-123,103)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_046b5b4aef6f21736110c92379a77cec @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_046b5b4aef6f21736110c92379a77cec @u0 @u1))))
    :qid haseqTm_refine_046b5b4aef6f21736110c92379a77cec))
  :named haseqTm_refine_046b5b4aef6f21736110c92379a77cec))
; binder_x_018679d4c80a3b39849bab1bfaf1ca97_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_018679d4c80a3b39849bab1bfaf1ca97_8
   (Tm_refine_046b5b4aef6f21736110c92379a77cec uu___1162 uu___1160))
  :named binder_x_018679d4c80a3b39849bab1bfaf1ca97_8))
; ys : Prims.list 'b (Prims.list 'b)
(declare-fun x_fba6d72d529ba2103adce1e90ccfb862_9 () Term)
; binder_x_fba6d72d529ba2103adce1e90ccfb862_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_fba6d72d529ba2103adce1e90ccfb862_9
   (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4))
  :named binder_x_fba6d72d529ba2103adce1e90ccfb862_9))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Common.__lemma_map_opt_dec_lenx
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.__lemma_map_opt_dec_lenx@tok (Universe Universe Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys /\
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.length xs == FStar.List.Tot.Base.length ys ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       ((xs, ys) == ([], []) ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? (xs, ys)._1 && Nil? (xs, ys)._2) ==>
;         (forall (b: 'a) (b: Prims.list 'a) (b: 'b) (b: Prims.list 'b).
;             (xs, ys) == (b :: b, b :: b) ==>
;             b << top /\
;             (forall (any_result: Prims.list 'a).
;                 b == any_result ==>
;                 (top << top \/ (b << xs \/ b === xs /\ b << ys)) /\
;                 (forall (any_result: Prims.list 'b).
;                     b == any_result ==>
;                     Pulse.Common.map_opt_dec top f b == FStar.Pervasives.Native.Some b /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.List.Tot.Base.length b == FStar.List.Tot.Base.length b ==>
;                         k pure_result)))) /\
;         (~(Cons? (xs, ys)._1 && Cons? (xs, ys)._2) ==>
;           (forall (b: Prims.list 'a & Prims.list 'b). (xs, ys) == b ==> Prims.l_False))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __lemma_map_opt_dec_lenx’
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
   ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(126,4-130,23)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Common.fst(124,20-124,51); use=Pulse.Common.fst(126,4-130,23)
       (=
        (Pulse.Common.map_opt_dec
         uu___1162
         uu___1161
         uu___1160
         x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
         x_44487f353f8afbcd2280dfcd4123e413_4
         x_d92439284dc52e77032fce2def5a664f_5
         x_4f0e7cf94cf00e98f38e600857676c3b_6
         x_652c49c4b43ce02cf0b38cdd0b8a09c0_7
         x_018679d4c80a3b39849bab1bfaf1ca97_8)
        (FStar.Pervasives.Native.Some
         uu___1161
         (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
         x_fba6d72d529ba2103adce1e90ccfb862_9))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(126,4-130,23)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Common.fst(125,19-125,45); use=Pulse.Common.fst(126,4-130,23)
           (or
            label_2
            ;; def=Pulse.Common.fst(125,19-125,45); use=Pulse.Common.fst(126,4-130,23)
            (=
             (FStar.List.Tot.Base.length
              uu___1162
              x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
              x_018679d4c80a3b39849bab1bfaf1ca97_8)
             (FStar.List.Tot.Base.length
              uu___1161
              x_44487f353f8afbcd2280dfcd4123e413_4
              x_fba6d72d529ba2103adce1e90ccfb862_9))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(126,4-130,23)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(126,4-130,23)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(126,4-130,23)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(126,4-130,23)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(126,4-130,23)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(126,4-130,23)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(126,4-130,23)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(126,4-130,23)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(126,4-130,23)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(126,4-130,23)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.Common.fst(126,4-130,23)
         (and
          (implies
           ;; def=Pulse.Common.fst(126,10-127,12); use=Pulse.Common.fst(126,10-127,12)
           (=
            (FStar.Pervasives.Native.Mktuple2
             uu___1162
             uu___1161
             (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
             (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
             x_018679d4c80a3b39849bab1bfaf1ca97_8
             x_fba6d72d529ba2103adce1e90ccfb862_9)
            (FStar.Pervasives.Native.Mktuple2
             uu___1162
             uu___1161
             (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
             (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
             (Prims.Nil uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
             (Prims.Nil uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(126,4-130,23)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(126,4-130,23)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(126,4-130,23)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(126,4-130,23)
           (not
            ;; def=Pulse.Common.fst(127,6-127,12); use=Pulse.Common.fst(127,6-127,12)
            (and
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___1162
               x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___1162
                uu___1161
                (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                (FStar.Pervasives.Native.Mktuple2
                 uu___1162
                 uu___1161
                 (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                 (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                 x_018679d4c80a3b39849bab1bfaf1ca97_8
                 x_fba6d72d529ba2103adce1e90ccfb862_9))))
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___1161
               x_44487f353f8afbcd2280dfcd4123e413_4
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___1162
                uu___1161
                (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                (FStar.Pervasives.Native.Mktuple2
                 uu___1162
                 uu___1161
                 (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                 (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                 x_018679d4c80a3b39849bab1bfaf1ca97_8
                 x_fba6d72d529ba2103adce1e90ccfb862_9))))))
           ;; def=Prims.fst(355,2-355,39); use=Pulse.Common.fst(126,4-130,23)
           (and
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(126,4-130,23)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(126,4-130,23)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3))
                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(126,4-130,23)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 x_44487f353f8afbcd2280dfcd4123e413_4)
                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(126,4-130,23)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4))
                         ;; def=Pulse.Common.fst(126,10-128,18); use=Pulse.Common.fst(126,10-128,18)
                         (=
                          (FStar.Pervasives.Native.Mktuple2
                           uu___1162
                           uu___1161
                           (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                           (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                           x_018679d4c80a3b39849bab1bfaf1ca97_8
                           x_fba6d72d529ba2103adce1e90ccfb862_9)
                          (FStar.Pervasives.Native.Mktuple2
                           uu___1162
                           uu___1161
                           (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                           (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                           (Prims.Cons uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3 @x2 @x3)
                           (Prims.Cons uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4 @x4 @x5))))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(126,4-130,23)
                        (and
                         ;; def=Pulse.Common.fst(123,92-123,101); use=Pulse.Common.fst(129,37-129,39)
                         (or
                          label_3
                          ;; def=Pulse.Common.fst(123,92-123,101); use=Pulse.Common.fst(129,37-129,39)
                          (Valid
                           ;; def=Pulse.Common.fst(123,92-123,101); use=Pulse.Common.fst(129,37-129,39)
                           (Prims.precedes
                            uu___1162
                            uu___1160
                            (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                            x_d92439284dc52e77032fce2def5a664f_5
                            @x3
                            x_4f0e7cf94cf00e98f38e600857676c3b_6)))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(126,4-130,23)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3))
                             ;; def=Pulse.Common.fst(123,79-128,11); use=Pulse.Common.fst(126,4-130,23)
                             (= @x3 @x6))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(126,4-130,23)
                            (and
                             ;; def=Pulse.Common.fst(123,34-130,23); use=Pulse.Common.fst(129,40-129,42)
                             (or
                              label_4
                              ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(129,40-129,42)
                              (Valid
                               ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(129,40-129,42)
                               (Prims.precedes
                                uu___1160
                                uu___1160
                                x_d92439284dc52e77032fce2def5a664f_5
                                x_d92439284dc52e77032fce2def5a664f_5
                                x_4f0e7cf94cf00e98f38e600857676c3b_6
                                x_4f0e7cf94cf00e98f38e600857676c3b_6))
                              ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(129,40-129,42)
                              (Valid
                               ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(129,40-129,42)
                               (Prims.precedes
                                uu___1162
                                uu___1162
                                (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                                (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                                @x3
                                x_018679d4c80a3b39849bab1bfaf1ca97_8))
                              ;; def=Pulse.Common.fst(123,79-130,23); use=Pulse.Common.fst(129,40-129,42)
                              (and
                               ;; def=Pulse.Common.fst(123,79-123,81); use=Pulse.Common.fst(129,40-129,42)
                               (Valid
                                ;; def=Pulse.Common.fst(123,79-123,81); use=Pulse.Common.fst(129,40-129,42)
                                (Prims.op_Equals_Equals_Equals
                                 uu___1162
                                 (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                                 (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                                 @x3
                                 x_018679d4c80a3b39849bab1bfaf1ca97_8))
                               ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(129,40-129,42)
                               (Valid
                                ;; def=Pulse.Common.fst(126,4-130,23); use=Pulse.Common.fst(129,40-129,42)
                                (Prims.precedes
                                 uu___1161
                                 uu___1161
                                 (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                                 (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                                 @x5
                                 x_fba6d72d529ba2103adce1e90ccfb862_9))))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(126,4-130,23)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4))
                                 ;; def=Pulse.Common.fst(123,105-128,18); use=Pulse.Common.fst(126,4-130,23)
                                 (= @x5 @x7))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(129,6-129,30)
                                (and
                                 ;; def=Pulse.Common.fst(124,20-124,51); use=Pulse.Common.fst(129,6-129,30)
                                 (or
                                  label_5
                                  ;; def=Pulse.Common.fst(124,20-124,51); use=Pulse.Common.fst(129,6-129,30)
                                  (=
                                   (Pulse.Common.map_opt_dec
                                    uu___1162
                                    uu___1161
                                    uu___1160
                                    x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
                                    x_44487f353f8afbcd2280dfcd4123e413_4
                                    x_d92439284dc52e77032fce2def5a664f_5
                                    x_4f0e7cf94cf00e98f38e600857676c3b_6
                                    x_652c49c4b43ce02cf0b38cdd0b8a09c0_7
                                    @x3)
                                   (FStar.Pervasives.Native.Some
                                    uu___1161
                                    (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                                    @x5)))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(129,6-129,30)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=Pulse.Common.fst(125,19-125,45); use=Pulse.Common.fst(129,6-129,30)
                                     (=
                                      (FStar.List.Tot.Base.length
                                       uu___1162
                                       x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
                                       @x3)
                                      (FStar.List.Tot.Base.length
                                       uu___1161
                                       x_44487f353f8afbcd2280dfcd4123e413_4
                                       @x5)))
                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(129,6-129,30)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(129,6-129,30)
                                     (ApplyTT @x1 @x8)))
                                   :qid @query.11))))
                               :qid @query.10))))
                           :qid @query.9))))
                       :qid @query.8)))
                    :qid @query.7)))
                 :qid @query.6)))
              :qid @query.5))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(126,4-130,23)
             (not
              ;; def=Pulse.Common.fst(128,6-128,18); use=Pulse.Common.fst(128,6-128,18)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1162
                 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___1162
                  uu___1161
                  (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                  (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___1162
                   uu___1161
                   (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                   (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                   x_018679d4c80a3b39849bab1bfaf1ca97_8
                   x_fba6d72d529ba2103adce1e90ccfb862_9))))
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1161
                 x_44487f353f8afbcd2280dfcd4123e413_4
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___1162
                  uu___1161
                  (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                  (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___1162
                   uu___1161
                   (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                   (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                   x_018679d4c80a3b39849bab1bfaf1ca97_8
                   x_fba6d72d529ba2103adce1e90ccfb862_9))))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(126,4-130,23)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType
                  @x2
                  (FStar.Pervasives.Native.tuple2
                   uu___1162
                   uu___1161
                   (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                   (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)))
                 ;; def=Pulse.Common.fst(126,10-130,7); use=Pulse.Common.fst(126,10-130,7)
                 (=
                  (FStar.Pervasives.Native.Mktuple2
                   uu___1162
                   uu___1161
                   (Prims.list uu___1162 x_03c894a4d5fad1f7ac0eddd314f2d4c7_3)
                   (Prims.list uu___1161 x_44487f353f8afbcd2280dfcd4123e413_4)
                   x_018679d4c80a3b39849bab1bfaf1ca97_8
                   x_fba6d72d529ba2103adce1e90ccfb862_9)
                  @x2))
                label_6)
               :qid @query.12)))))))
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

; QUERY ID: (Pulse.Common.__lemma_map_opt_dec_lenx, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___412 () Universe)
; universe local constant
(declare-fun uu___413 () Universe)
; universe local constant
(declare-fun uu___414 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   ('z: Type)
;   (top: 'z)
;   (f: (x: 'a{x << top} -> FStar.Pervasives.Native.option 'b))
;   (xs: Prims.list 'a {xs << top}).
;   (forall (_: Prims.squash (Some? (Pulse.Common.map_opt_dec top f xs))).
;       (* - Could not prove post-condition *) Some? (Pulse.Common.map_opt_dec top f xs)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Some? (Pulse.Common.map_opt_dec top f xs) /\
;       (forall (pure_result: Prims.unit).
;           FStar.List.Tot.Base.length xs ==
;           FStar.List.Tot.Base.length (Pulse.Common.map_opt_dec top f xs).v ==>
;           p pure_result) ==>
;       (forall (b: FStar.Pervasives.Native.option (Prims.list 'b)).
;           Pulse.Common.map_opt_dec top f xs == b ==>
;           (~(Some? b) ==> Prims.l_False) /\
;           (forall (b: Prims.list 'b).
;               b == FStar.Pervasives.Native.Some b ==>
;               Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some b /\
;               (forall (pure_result: Prims.unit).
;                   FStar.List.Tot.Base.length xs == FStar.List.Tot.Base.length b ==> p pure_result)))
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_map_opt_dec_lenx’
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
       (HasType @x0 (Tm_type uu___412))
       (HasType @x1 (Tm_type uu___413))
       (HasType @x2 (Tm_type uu___414))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca uu___412 uu___414 @x0 @x2 @x3 uu___413 @x1))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___412 uu___414 @x0 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Common.fst(136,3-137,40); use=Pulse.Common.fst(136,3-137,40)
       (forall ((@x6 Term))
        (! (implies
          (HasType
           @x6
           (Prims.squash
            (Prims.b2t
             (FStar.Pervasives.Native.uu___is_Some
              uu___413
              (Prims.list uu___413 @x1)
              (Pulse.Common.map_opt_dec uu___412 uu___413 uu___414 @x0 @x1 @x2 @x3 @x4 @x5)))))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(134,52-134,74)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Common.fst(136,3-137,40)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___413
             (Prims.list uu___413 @x1)
             (Pulse.Common.map_opt_dec uu___412 uu___413 uu___414 @x0 @x1 @x2 @x3 @x4 @x5)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Common.fst(133,20-133,48); use=Pulse.Common.fst(136,3-137,40)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___413
             (Prims.list uu___413 @x1)
             (Pulse.Common.map_opt_dec uu___412 uu___413 uu___414 @x0 @x1 @x2 @x3 @x4 @x5)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(136,3-137,40)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_2 (HasType @x7 Prims.unit))
               ;; def=Pulse.Common.fst(134,19-134,75); use=Pulse.Common.fst(136,3-137,40)
               (or
                label_3
                ;; def=Pulse.Common.fst(134,19-134,75); use=Pulse.Common.fst(136,3-137,40)
                (=
                 (FStar.List.Tot.Base.length uu___412 @x0 @x5)
                 (FStar.List.Tot.Base.length
                  uu___413
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___413
                   (Prims.list uu___413 @x1)
                   (Pulse.Common.map_opt_dec uu___412 uu___413 uu___414 @x0 @x1 @x2 @x3 @x4 @x5))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(136,3-137,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(136,3-137,40)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(136,3-137,40)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(136,3-137,40)
                (ApplyTT @x6 @x7)))
             :qid @query.3)))
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(136,3-137,40)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (FStar.Pervasives.Native.option uu___413 (Prims.list uu___413 @x1)))
              ;; def=Pulse.Common.fst(136,8-136,38); use=Pulse.Common.fst(136,8-136,38)
              (= (Pulse.Common.map_opt_dec uu___412 uu___413 uu___414 @x0 @x1 @x2 @x3 @x4 @x5) @x7))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(136,3-137,40)
             (and
              (implies
               ;; def=Pulse.Common.fst(136,8-136,15); use=Pulse.Common.fst(136,8-136,15)
               (not
                ;; def=Pulse.Common.fst(136,8-136,15); use=Pulse.Common.fst(136,8-136,15)
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some uu___413 (Prims.list uu___413 @x1) @x7)))
               label_4)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(136,3-137,40)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (Prims.list uu___413 @x1))
                  ;; def=Pulse.Common.fst(136,8-136,15); use=Pulse.Common.fst(136,8-136,15)
                  (= @x7 (FStar.Pervasives.Native.Some uu___413 (Prims.list uu___413 @x1) @x8)))
                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(137,4-137,28)
                 (and
                  ;; def=Pulse.Common.fst(124,20-124,51); use=Pulse.Common.fst(137,4-137,28)
                  (or
                   label_5
                   ;; def=Pulse.Common.fst(124,20-124,51); use=Pulse.Common.fst(137,4-137,28)
                   (=
                    (Pulse.Common.map_opt_dec uu___412 uu___413 uu___414 @x0 @x1 @x2 @x3 @x4 @x5)
                    (FStar.Pervasives.Native.Some uu___413 (Prims.list uu___413 @x1) @x8)))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(137,4-137,28)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 Prims.unit)
                      ;; def=Pulse.Common.fst(125,19-125,45); use=Pulse.Common.fst(137,4-137,28)
                      (=
                       (FStar.List.Tot.Base.length uu___412 @x0 @x5)
                       (FStar.List.Tot.Base.length uu___413 @x1 @x8)))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(137,4-137,28)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(137,4-137,28)
                      (ApplyTT @x6 @x9)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.4)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.lemma_map_opt_dec_lenx, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1044 () Universe)
; universe local constant
(declare-fun uu___1043 () Universe)
; 'z : Type (Type)
(declare-fun x_d103f4496393b83d71486c6bb6dc1819_2 () Term)
; binder_x_d103f4496393b83d71486c6bb6dc1819_2
;;; Fact-ids: 
(assert
 (! (HasType x_d103f4496393b83d71486c6bb6dc1819_2 (Tm_type uu___1044))
  :named binder_x_d103f4496393b83d71486c6bb6dc1819_2))
; a : Type (Type)
(declare-fun x_0b8e38e031b34a63a315e118437b0d73_3 () Term)
; binder_x_0b8e38e031b34a63a315e118437b0d73_3
;;; Fact-ids: 
(assert
 (! (HasType x_0b8e38e031b34a63a315e118437b0d73_3 (Tm_type uu___1043))
  :named binder_x_0b8e38e031b34a63a315e118437b0d73_3))
; top : 'z ('z)
(declare-fun x_d1dad3454b5b2edf0d986151a1d54fb1_4 () Term)
; binder_x_d1dad3454b5b2edf0d986151a1d54fb1_4
;;; Fact-ids: 
(assert
 (! (HasType x_d1dad3454b5b2edf0d986151a1d54fb1_4 x_d103f4496393b83d71486c6bb6dc1819_2)
  :named binder_x_d1dad3454b5b2edf0d986151a1d54fb1_4))
; l : l: Prims.list a {l << top} (l: Prims.list a {l << top})
(declare-fun x_c073c67c7558c73c210a366bac10afd8_5 () Term)
(declare-fun Tm_refine_e6e226f23129c0f6d52f090c06b83309 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,30-140,52); use=Pulse.Common.fst(140,30-140,52)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_e6e226f23129c0f6d52f090c06b83309 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e6e226f23129c0f6d52f090c06b83309 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e6e226f23129c0f6d52f090c06b83309))
  :named refinement_kinding_Tm_refine_e6e226f23129c0f6d52f090c06b83309))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,30-140,52); use=Pulse.Common.fst(140,30-140,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e6e226f23129c0f6d52f090c06b83309 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_0b8e38e031b34a63a315e118437b0d73_3))
      ;; def=Pulse.Common.fst(140,42-140,50); use=Pulse.Common.fst(140,42-140,50)
      (Valid
       ;; def=Pulse.Common.fst(140,42-140,50); use=Pulse.Common.fst(140,42-140,50)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_0b8e38e031b34a63a315e118437b0d73_3)
        x_d103f4496393b83d71486c6bb6dc1819_2
        @x1
        x_d1dad3454b5b2edf0d986151a1d54fb1_4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e6e226f23129c0f6d52f090c06b83309 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_e6e226f23129c0f6d52f090c06b83309))
  :named refinement_interpretation_Tm_refine_e6e226f23129c0f6d52f090c06b83309))
; haseq for Tm_refine_e6e226f23129c0f6d52f090c06b83309
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,30-140,52); use=Pulse.Common.fst(140,30-140,52)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e6e226f23129c0f6d52f090c06b83309 @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_0b8e38e031b34a63a315e118437b0d73_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e6e226f23129c0f6d52f090c06b83309 @u0 @u1))))
    :qid haseqTm_refine_e6e226f23129c0f6d52f090c06b83309))
  :named haseqTm_refine_e6e226f23129c0f6d52f090c06b83309))
; binder_x_c073c67c7558c73c210a366bac10afd8_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_c073c67c7558c73c210a366bac10afd8_5
   (Tm_refine_e6e226f23129c0f6d52f090c06b83309 uu___1043 uu___1044))
  :named binder_x_c073c67c7558c73c210a366bac10afd8_5))
; i : i: Prims.nat{i < FStar.List.Tot.Base.length l} (i: Prims.nat{i < FStar.List.Tot.Base.length l})
(declare-fun x_8ed85d9d3988bdc3c96e920a1d8aa88f_6 () Term)
(declare-fun Tm_refine_22e31917ea25466a073666fc929d30f7 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,53-140,78); use=Pulse.Common.fst(140,53-140,78)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_22e31917ea25466a073666fc929d30f7 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_22e31917ea25466a073666fc929d30f7 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_22e31917ea25466a073666fc929d30f7))
  :named refinement_kinding_Tm_refine_22e31917ea25466a073666fc929d30f7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,53-140,78); use=Pulse.Common.fst(140,53-140,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_22e31917ea25466a073666fc929d30f7 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(140,62-140,76); use=Pulse.Common.fst(140,62-140,76)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_0b8e38e031b34a63a315e118437b0d73_3
         x_c073c67c7558c73c210a366bac10afd8_5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_22e31917ea25466a073666fc929d30f7 @u2)))
    :qid refinement_interpretation_Tm_refine_22e31917ea25466a073666fc929d30f7))
  :named refinement_interpretation_Tm_refine_22e31917ea25466a073666fc929d30f7))
; haseq for Tm_refine_22e31917ea25466a073666fc929d30f7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,53-140,78); use=Pulse.Common.fst(140,53-140,78)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_22e31917ea25466a073666fc929d30f7 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_22e31917ea25466a073666fc929d30f7 @u0))))
    :qid haseqTm_refine_22e31917ea25466a073666fc929d30f7))
  :named haseqTm_refine_22e31917ea25466a073666fc929d30f7))
; binder_x_8ed85d9d3988bdc3c96e920a1d8aa88f_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ed85d9d3988bdc3c96e920a1d8aa88f_6
   (Tm_refine_22e31917ea25466a073666fc929d30f7 uu___1043))
  :named binder_x_8ed85d9d3988bdc3c96e920a1d8aa88f_6))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Common.dec_index (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.dec_index@tok (Universe Universe) Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6bf8c2669ab97376c919bf5da889fda0 (Universe Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(145,15-145,24)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 @u0 @u1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 @u0 @u1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bf8c2669ab97376c919bf5da889fda0))
  :named refinement_kinding_Tm_refine_6bf8c2669ab97376c919bf5da889fda0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(145,15-145,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 @u2 @u3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(140,62-140,76); use=Pulse.Common.fst(145,15-145,24)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 x_0b8e38e031b34a63a315e118437b0d73_3 @x4)))
      ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(145,15-145,24)
      ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(145,15-145,24)
      (or
       ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,15-145,24)
       (Valid
        ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,15-145,24)
        (Prims.precedes
         @u3
         @u3
         x_d103f4496393b83d71486c6bb6dc1819_2
         x_d103f4496393b83d71486c6bb6dc1819_2
         x_d1dad3454b5b2edf0d986151a1d54fb1_4
         x_d1dad3454b5b2edf0d986151a1d54fb1_4))
       ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,15-145,24)
       (Valid
        ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,15-145,24)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_0b8e38e031b34a63a315e118437b0d73_3)
         (Prims.list @u2 x_0b8e38e031b34a63a315e118437b0d73_3)
         @x4
         x_c073c67c7558c73c210a366bac10afd8_5))
       ;; def=Pulse.Common.fst(140,31-145,36); use=Pulse.Common.fst(145,15-145,24)
       (and
        ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(145,15-145,24)
        (Valid
         ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(145,15-145,24)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_0b8e38e031b34a63a315e118437b0d73_3)
          (Prims.list @u2 x_0b8e38e031b34a63a315e118437b0d73_3)
          @x4
          x_c073c67c7558c73c210a366bac10afd8_5))
        ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,15-145,24)
        (Valid
         ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,15-145,24)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_8ed85d9d3988bdc3c96e920a1d8aa88f_6))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 @u2 @u3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bf8c2669ab97376c919bf5da889fda0))
  :named refinement_interpretation_Tm_refine_6bf8c2669ab97376c919bf5da889fda0))
; haseq for Tm_refine_6bf8c2669ab97376c919bf5da889fda0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(145,15-145,24)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 @u0 @u1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 @u0 @u1 @x2))))
    :qid haseqTm_refine_6bf8c2669ab97376c919bf5da889fda0))
  :named haseqTm_refine_6bf8c2669ab97376c919bf5da889fda0))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit). FStar.List.Tot.Base.index l i << top ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~((l, i)._2 = 0) /\ ~(Cons? (l, i)._1) ==> Prims.l_False) /\
;       (forall (b: Prims.list a).
;           (l, i) == (b, 0) ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~((l, i)._2 = 0) ==>
;         (forall (b: a) (b: Prims.list a) (b: Prims.int).
;             (l, i) == (b :: b, b) ==>
;             b << top /\
;             (forall (any_result: Prims.list a).
;                 b == any_result ==>
;                 i - 1 >= 0 /\ i - 1 < FStar.List.Tot.Base.length b /\
;                 (top << top \/ (b << l \/ b === l /\ i - 1 << i)) /\
;                 (forall (return_val:
;                     i:
;                     (i: Prims.nat{i < FStar.List.Tot.Base.length b})
;                       {top << top \/ (b << l \/ b === l /\ i << i)}).
;                     return_val == i - 1 ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.List.Tot.Base.index b (i - 1) << top ==> k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec dec_index’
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
   ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(143,2-145,36)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(143,2-145,36)
           (or
            label_2
            ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(143,2-145,36)
            (Valid
             ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(143,2-145,36)
             (Prims.precedes
              uu___1043
              uu___1044
              x_0b8e38e031b34a63a315e118437b0d73_3
              x_d103f4496393b83d71486c6bb6dc1819_2
              (FStar.List.Tot.Base.index
               uu___1043
               x_0b8e38e031b34a63a315e118437b0d73_3
               x_c073c67c7558c73c210a366bac10afd8_5
               x_8ed85d9d3988bdc3c96e920a1d8aa88f_6)
              x_d1dad3454b5b2edf0d986151a1d54fb1_4))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(143,2-145,36)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(143,2-145,36)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(143,2-145,36)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(143,2-145,36)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(143,2-145,36)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(143,2-145,36)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(143,2-145,36)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(143,2-145,36)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(143,2-145,36)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(143,2-145,36)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(143,2-145,36)
         (and
          (implies
           ;; def=Pulse.Common.fst(144,4-145,11); use=Pulse.Common.fst(144,4-145,11)
           (and
            ;; def=Pulse.Common.fst(144,4-144,8); use=Pulse.Common.fst(144,4-144,8)
            (not
             ;; def=Pulse.Common.fst(144,4-144,8); use=Pulse.Common.fst(144,4-144,8)
             (=
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               uu___1043
               U_zero
               (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
               Prims.int
               (FStar.Pervasives.Native.Mktuple2
                uu___1043
                U_zero
                (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                Prims.int
                x_c073c67c7558c73c210a366bac10afd8_5
                x_8ed85d9d3988bdc3c96e920a1d8aa88f_6))
              (BoxInt 0)))
            ;; def=Pulse.Common.fst(145,4-145,11); use=Pulse.Common.fst(145,4-145,11)
            (not
             ;; def=Pulse.Common.fst(145,4-145,11); use=Pulse.Common.fst(145,4-145,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___1043
               x_0b8e38e031b34a63a315e118437b0d73_3
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___1043
                U_zero
                (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                Prims.int
                (FStar.Pervasives.Native.Mktuple2
                 uu___1043
                 U_zero
                 (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                 Prims.int
                 x_c073c67c7558c73c210a366bac10afd8_5
                 x_8ed85d9d3988bdc3c96e920a1d8aa88f_6))))))
           label_3)
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(143,2-145,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3))
              ;; def=Pulse.Common.fst(143,8-144,8); use=Pulse.Common.fst(143,8-144,8)
              (=
               (FStar.Pervasives.Native.Mktuple2
                uu___1043
                U_zero
                (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                Prims.int
                x_c073c67c7558c73c210a366bac10afd8_5
                x_8ed85d9d3988bdc3c96e920a1d8aa88f_6)
               (FStar.Pervasives.Native.Mktuple2
                uu___1043
                U_zero
                (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                Prims.int
                @x2
                (BoxInt 0))))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(143,2-145,36)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(143,2-145,36)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(143,2-145,36)
                 (ApplyTT @x1 @x3)))
               :qid @query.5)))
            :qid @query.4))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(143,2-145,36)
           (not
            ;; def=Pulse.Common.fst(144,4-144,8); use=Pulse.Common.fst(144,4-144,8)
            (=
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___1043
              U_zero
              (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
              Prims.int
              (FStar.Pervasives.Native.Mktuple2
               uu___1043
               U_zero
               (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
               Prims.int
               x_c073c67c7558c73c210a366bac10afd8_5
               x_8ed85d9d3988bdc3c96e920a1d8aa88f_6))
             (BoxInt 0)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(143,2-145,36)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_0b8e38e031b34a63a315e118437b0d73_3)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(143,2-145,36)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(143,2-145,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.int)
                     ;; def=Pulse.Common.fst(143,8-145,11); use=Pulse.Common.fst(143,8-145,11)
                     (=
                      (FStar.Pervasives.Native.Mktuple2
                       uu___1043
                       U_zero
                       (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                       Prims.int
                       x_c073c67c7558c73c210a366bac10afd8_5
                       x_8ed85d9d3988bdc3c96e920a1d8aa88f_6)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___1043
                       U_zero
                       (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                       Prims.int
                       (Prims.Cons uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3 @x2 @x3)
                       @x4)))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(143,2-145,36)
                    (and
                     ;; def=Pulse.Common.fst(140,42-140,50); use=Pulse.Common.fst(145,29-145,30)
                     (or
                      label_4
                      ;; def=Pulse.Common.fst(140,42-140,50); use=Pulse.Common.fst(145,29-145,30)
                      (Valid
                       ;; def=Pulse.Common.fst(140,42-140,50); use=Pulse.Common.fst(145,29-145,30)
                       (Prims.precedes
                        uu___1043
                        uu___1044
                        (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                        x_d103f4496393b83d71486c6bb6dc1819_2
                        @x3
                        x_d1dad3454b5b2edf0d986151a1d54fb1_4)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(143,2-145,36)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3))
                         ;; def=Pulse.Common.fst(140,31-145,8); use=Pulse.Common.fst(143,2-145,36)
                         (= @x3 @x5))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(143,2-145,36)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(145,31-145,36)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(145,31-145,36)
                          (>=
                           (BoxInt_proj_0
                            (Prims.op_Subtraction x_8ed85d9d3988bdc3c96e920a1d8aa88f_6 (BoxInt 1)))
                           0))
                         ;; def=Pulse.Common.fst(140,62-140,76); use=Pulse.Common.fst(145,31-145,36)
                         (or
                          label_6
                          ;; def=Pulse.Common.fst(140,62-140,76); use=Pulse.Common.fst(145,31-145,36)
                          (<
                           (BoxInt_proj_0
                            (Prims.op_Subtraction x_8ed85d9d3988bdc3c96e920a1d8aa88f_6 (BoxInt 1)))
                           (BoxInt_proj_0
                            (FStar.List.Tot.Base.length
                             uu___1043
                             x_0b8e38e031b34a63a315e118437b0d73_3
                             @x3))))
                         ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(145,31-145,36)
                         (or
                          label_7
                          ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,31-145,36)
                          (Valid
                           ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,31-145,36)
                           (Prims.precedes
                            uu___1044
                            uu___1044
                            x_d103f4496393b83d71486c6bb6dc1819_2
                            x_d103f4496393b83d71486c6bb6dc1819_2
                            x_d1dad3454b5b2edf0d986151a1d54fb1_4
                            x_d1dad3454b5b2edf0d986151a1d54fb1_4))
                          ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,31-145,36)
                          (Valid
                           ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,31-145,36)
                           (Prims.precedes
                            uu___1043
                            uu___1043
                            (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                            (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                            @x3
                            x_c073c67c7558c73c210a366bac10afd8_5))
                          ;; def=Pulse.Common.fst(140,31-145,36); use=Pulse.Common.fst(145,31-145,36)
                          (and
                           ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(145,31-145,36)
                           (Valid
                            ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(145,31-145,36)
                            (Prims.op_Equals_Equals_Equals
                             uu___1043
                             (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                             (Prims.list uu___1043 x_0b8e38e031b34a63a315e118437b0d73_3)
                             @x3
                             x_c073c67c7558c73c210a366bac10afd8_5))
                           ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,31-145,36)
                           (Valid
                            ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(145,31-145,36)
                            (Prims.precedes
                             U_zero
                             U_zero
                             Prims.nat
                             Prims.nat
                             (Prims.op_Subtraction x_8ed85d9d3988bdc3c96e920a1d8aa88f_6 (BoxInt 1))
                             x_8ed85d9d3988bdc3c96e920a1d8aa88f_6))))
                         ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(143,2-145,36)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (Tm_refine_6bf8c2669ab97376c919bf5da889fda0 uu___1043 uu___1044 @x3))
                             ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(143,2-145,36)
                             (=
                              @x6
                              (Prims.op_Subtraction x_8ed85d9d3988bdc3c96e920a1d8aa88f_6 (BoxInt 1))))
                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(145,15-145,24)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(145,15-145,24)
                                (Valid
                                 ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(145,15-145,24)
                                 (Prims.precedes
                                  uu___1043
                                  uu___1044
                                  x_0b8e38e031b34a63a315e118437b0d73_3
                                  x_d103f4496393b83d71486c6bb6dc1819_2
                                  (FStar.List.Tot.Base.index
                                   uu___1043
                                   x_0b8e38e031b34a63a315e118437b0d73_3
                                   @x3
                                   (Prims.op_Subtraction
                                    x_8ed85d9d3988bdc3c96e920a1d8aa88f_6
                                    (BoxInt 1)))
                                  x_d1dad3454b5b2edf0d986151a1d54fb1_4)))
                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(145,15-145,24)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(145,15-145,24)
                                (ApplyTT @x1 @x7)))
                              :qid @query.11)))
                           :qid @query.10))))
                       :qid @query.9))))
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

; QUERY ID: (Pulse.Common.dec_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1044 () Universe)
; universe local constant
(declare-fun uu___1043 () Universe)
(declare-fun label_1 () Bool)



(declare-fun
 Tm_refine_c3016713858fdadc69a16d58f6f1910a
 (Universe Universe Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(140,22-145,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_c3016713858fdadc69a16d58f6f1910a @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_c3016713858fdadc69a16d58f6f1910a @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c3016713858fdadc69a16d58f6f1910a))
  :named refinement_kinding_Tm_refine_c3016713858fdadc69a16d58f6f1910a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(140,22-145,36)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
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
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_c3016713858fdadc69a16d58f6f1910a @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(140,62-140,76); use=Pulse.Common.fst(140,62-140,76)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x4 @x5)))
      ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(140,22-145,36)
      ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(140,22-145,36)
      (or
       ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
       (Valid
        ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
        (Prims.precedes @u3 @u3 @x6 @x7 @x8 @x9))
       ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(140,22-145,36)
       (and
        ;; def=Pulse.Common.fst(140,22-140,25); use=Pulse.Common.fst(140,22-140,25)
        (Valid
         ;; def=Pulse.Common.fst(140,22-140,25); use=Pulse.Common.fst(140,22-140,25)
         (Prims.op_Equals_Equals_Equals @u3 @x6 @x7 @x8 @x9))
        ;; def=Pulse.Common.fst(140,31-145,36); use=Pulse.Common.fst(140,31-145,36)
        (or
         ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
         (Valid
          ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
          (Prims.precedes @u2 @u2 (Prims.list @u2 @x4) (Prims.list @u2 @x10) @x5 @x11))
         ;; def=Pulse.Common.fst(140,31-145,36); use=Pulse.Common.fst(140,31-145,36)
         (and
          ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(140,31-140,32)
          (Valid
           ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(140,31-140,32)
           (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x4) (Prims.list @u2 @x10) @x5 @x11))
          ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
          (Valid
           ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(143,2-145,36)
           (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x12))))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_c3016713858fdadc69a16d58f6f1910a @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_c3016713858fdadc69a16d58f6f1910a))
  :named refinement_interpretation_Tm_refine_c3016713858fdadc69a16d58f6f1910a))
; haseq for Tm_refine_c3016713858fdadc69a16d58f6f1910a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(140,22-145,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_c3016713858fdadc69a16d58f6f1910a @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_c3016713858fdadc69a16d58f6f1910a @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_c3016713858fdadc69a16d58f6f1910a))
  :named haseqTm_refine_c3016713858fdadc69a16d58f6f1910a))

; Encoding query formula : forall ('z: Type) (a: Type) (top: 'z) (l: Prims.list a {l << top})
;   (i: Prims.nat{i < FStar.List.Tot.Base.length l}) ('z: Type) (a: Type) (top: 'z)
;   (l: Prims.list a {l << top})
;   (i:
;   (i: Prims.nat{i < FStar.List.Tot.Base.length l})
;     {top << top \/ top === top /\ (l << l \/ l === l /\ i << i)}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   i < FStar.List.Tot.Base.length l /\ (top << top \/ top === top /\ (l << l \/ l === l /\ i << i)) ==>
;   i < FStar.List.Tot.Base.length l
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec dec_index’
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
   ;; def=Pulse.Common.fst(140,0-145,36); use=Pulse.Common.fst(140,0-145,36)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1044))
       (HasType @x1 (Tm_type uu___1043))
       (HasType @x2 @x0)
       (HasType @x3 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1043 uu___1044 @x1 @x0 @x2))
       (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___1043 @x1 @x3))
       (HasType @x5 (Tm_type uu___1044))
       (HasType @x6 (Tm_type uu___1043))
       (HasType @x7 @x5)
       (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1043 uu___1044 @x6 @x5 @x7))
       (HasType
        @x9
        (Tm_refine_c3016713858fdadc69a16d58f6f1910a
         uu___1043
         uu___1044
         @x6
         @x8
         @x5
         @x0
         @x7
         @x2
         @x1
         @x3
         @x4))
       (HasType @x10 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Pulse.Common.fst(140,62-140,76); use=Pulse.Common.fst(141,21-141,22)
       (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1043 @x6 @x8)))
       ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(141,21-141,22)
       ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(141,21-141,22)
       (or
        ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(141,21-141,22)
        (Valid
         ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(141,21-141,22)
         (Prims.precedes uu___1044 uu___1044 @x5 @x0 @x7 @x2))
        ;; def=Pulse.Common.fst(140,22-145,36); use=Pulse.Common.fst(141,21-141,22)
        (and
         ;; def=Pulse.Common.fst(140,22-140,25); use=Pulse.Common.fst(141,21-141,22)
         (Valid
          ;; def=Pulse.Common.fst(140,22-140,25); use=Pulse.Common.fst(141,21-141,22)
          (Prims.op_Equals_Equals_Equals uu___1044 @x5 @x0 @x7 @x2))
         ;; def=Pulse.Common.fst(140,31-145,36); use=Pulse.Common.fst(141,21-141,22)
         (or
          ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(141,21-141,22)
          (Valid
           ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(141,21-141,22)
           (Prims.precedes
            uu___1043
            uu___1043
            (Prims.list uu___1043 @x6)
            (Prims.list uu___1043 @x1)
            @x8
            @x3))
          ;; def=Pulse.Common.fst(140,31-145,36); use=Pulse.Common.fst(141,21-141,22)
          (and
           ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(141,21-141,22)
           (Valid
            ;; def=Pulse.Common.fst(140,31-140,32); use=Pulse.Common.fst(141,21-141,22)
            (Prims.op_Equals_Equals_Equals
             uu___1043
             (Prims.list uu___1043 @x6)
             (Prims.list uu___1043 @x1)
             @x8
             @x3))
           ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(141,21-141,22)
           (Valid
            ;; def=Pulse.Common.fst(143,2-145,36); use=Pulse.Common.fst(141,21-141,22)
            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x9 @x4)))))))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(141,21-141,22)
      (or
       label_1
       ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(141,21-141,22)
       (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1043 @x6 @x8)))))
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

; QUERY ID: (Pulse.Common.dec_index, 2)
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
(declare-fun Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 (Universe Term Term) Term)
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
; Lemma: Pulse.Common.dec_index
;;; Fact-ids: Name Pulse.Common.dec_index; Namespace Pulse.Common
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 @x2)
      (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u1 @u0 @x3 @x2 @x4))
      (HasType @x6 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u1 @x3 @x5)))
     ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(141,8-141,30)
     (Valid
      ;; def=Pulse.Common.fst(141,8-141,30); use=Pulse.Common.fst(141,8-141,30)
      (Prims.precedes
       @u1
       @u0
       @x3
       @x2
       (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u1 @x3 @x5 @x6)
       @x4)))
    :pattern
     ((Prims.precedes
       @u1
       @u0
       @x3
       @x2
       (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u1 @x3 @x5 @x6)
       @x4))
    :qid lemma_Pulse.Common.dec_index))
  :named lemma_Pulse.Common.dec_index))
; Lemma: Pulse.Common.lemma_map_opt_dec_lenx
;;; Fact-ids: Name Pulse.Common.lemma_map_opt_dec_lenx; Namespace Pulse.Common
(assert
 (! (forall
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x5)
      (HasType @x7 (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca @u0 @u2 @x3 @x5 @x6 @u1 @x4))
      (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u2 @x3 @x5 @x6))
      ;; def=Pulse.Common.fst(133,20-133,48); use=Pulse.Common.fst(133,20-133,48)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u1
        (Prims.list @u1 @x4)
        (Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
     ;; def=Pulse.Common.fst(134,19-134,75); use=Pulse.Common.fst(134,19-134,75)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x3 @x8)
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u1
       @x4
       (FStar.Pervasives.Native.__proj__Some__item__v
        @u1
        (Prims.list @u1 @x4)
        (Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((Pulse.Common.map_opt_dec.fuel_instrumented ZFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid lemma_Pulse.Common.lemma_map_opt_dec_lenx))
  :named lemma_Pulse.Common.lemma_map_opt_dec_lenx))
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
; refinement kinding
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___1548 () Universe)
; universe local constant
(declare-fun uu___1547 () Universe)
; universe local constant
(declare-fun uu___1546 () Universe)
; 'a : Type (Type)
(declare-fun x_565eb60ecc0b22575e270fb6c2a79af3_3 () Term)
; binder_x_565eb60ecc0b22575e270fb6c2a79af3_3
;;; Fact-ids: 
(assert
 (! (HasType x_565eb60ecc0b22575e270fb6c2a79af3_3 (Tm_type uu___1548))
  :named binder_x_565eb60ecc0b22575e270fb6c2a79af3_3))
; 'b : Type (Type)
(declare-fun x_59e5bd69275142c470ec4f36032c3141_4 () Term)
; binder_x_59e5bd69275142c470ec4f36032c3141_4
;;; Fact-ids: 
(assert
 (! (HasType x_59e5bd69275142c470ec4f36032c3141_4 (Tm_type uu___1547))
  :named binder_x_59e5bd69275142c470ec4f36032c3141_4))
; 'z : Type (Type)
(declare-fun x_8c751e1de0db34f9a124e518c9c0f684_5 () Term)
; binder_x_8c751e1de0db34f9a124e518c9c0f684_5
;;; Fact-ids: 
(assert
 (! (HasType x_8c751e1de0db34f9a124e518c9c0f684_5 (Tm_type uu___1546))
  :named binder_x_8c751e1de0db34f9a124e518c9c0f684_5))
; top : 'z ('z)
(declare-fun x_60781882dd45fd53f60023522f598d80_6 () Term)
; binder_x_60781882dd45fd53f60023522f598d80_6
;;; Fact-ids: 
(assert
 (! (HasType x_60781882dd45fd53f60023522f598d80_6 x_8c751e1de0db34f9a124e518c9c0f684_5)
  :named binder_x_60781882dd45fd53f60023522f598d80_6))
; f : x: 'a{x << top} -> FStar.Pervasives.Native.option 'b (x: 'a{x << top} -> FStar.Pervasives.Native.option 'b)
(declare-fun x_89e6b5276c24a3bfa00ff8f973409589_7 () Term)
(declare-fun Tm_refine_cc25e5941124bc6b921cc554677abeba (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,48-147,64); use=Pulse.Common.fst(147,48-147,64)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_cc25e5941124bc6b921cc554677abeba @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_cc25e5941124bc6b921cc554677abeba @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cc25e5941124bc6b921cc554677abeba))
  :named refinement_kinding_Tm_refine_cc25e5941124bc6b921cc554677abeba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,48-147,64); use=Pulse.Common.fst(147,48-147,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc25e5941124bc6b921cc554677abeba @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_565eb60ecc0b22575e270fb6c2a79af3_3)
      ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(147,54-147,62)
      (Valid
       ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(147,54-147,62)
       (Prims.precedes
        @u2
        @u3
        x_565eb60ecc0b22575e270fb6c2a79af3_3
        x_8c751e1de0db34f9a124e518c9c0f684_5
        @x1
        x_60781882dd45fd53f60023522f598d80_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc25e5941124bc6b921cc554677abeba @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_cc25e5941124bc6b921cc554677abeba))
  :named refinement_interpretation_Tm_refine_cc25e5941124bc6b921cc554677abeba))
; haseq for Tm_refine_cc25e5941124bc6b921cc554677abeba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,48-147,64); use=Pulse.Common.fst(147,48-147,64)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cc25e5941124bc6b921cc554677abeba @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_565eb60ecc0b22575e270fb6c2a79af3_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_cc25e5941124bc6b921cc554677abeba @u0 @u1))))
    :qid haseqTm_refine_cc25e5941124bc6b921cc554677abeba))
  :named haseqTm_refine_cc25e5941124bc6b921cc554677abeba))
; x: 'a{x << top} -> option 'b
(declare-fun Tm_arrow_48fbfa9df8636b08001d60be5b402127 (Universe Universe Universe) Term)
; kinding_Tm_arrow_48fbfa9df8636b08001d60be5b402127
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,48-147,77); use=Pulse.Common.fst(147,48-147,77)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_48fbfa9df8636b08001d60be5b402127 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_48fbfa9df8636b08001d60be5b402127 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_48fbfa9df8636b08001d60be5b402127))
  :named kinding_Tm_arrow_48fbfa9df8636b08001d60be5b402127))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,48-147,77); use=Pulse.Common.fst(147,48-147,77)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_48fbfa9df8636b08001d60be5b402127 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_48fbfa9df8636b08001d60be5b402127 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_48fbfa9df8636b08001d60be5b402127))
  :named Pulse.Common_pre_typing_Tm_arrow_48fbfa9df8636b08001d60be5b402127))
; interpretation_Tm_arrow_48fbfa9df8636b08001d60be5b402127
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,48-147,77); use=Pulse.Common.fst(147,48-147,77)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_48fbfa9df8636b08001d60be5b402127 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(147,48-147,77); use=Pulse.Common.fst(147,48-147,77)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_cc25e5941124bc6b921cc554677abeba @u1 @u2))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.Pervasives.Native.option @u3 x_59e5bd69275142c470ec4f36032c3141_4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_48fbfa9df8636b08001d60be5b402127.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_48fbfa9df8636b08001d60be5b402127 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_48fbfa9df8636b08001d60be5b402127))
  :named Pulse.Common_interpretation_Tm_arrow_48fbfa9df8636b08001d60be5b402127))
; binder_x_89e6b5276c24a3bfa00ff8f973409589_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_89e6b5276c24a3bfa00ff8f973409589_7
   (Tm_arrow_48fbfa9df8636b08001d60be5b402127 uu___1548 uu___1546 uu___1547))
  :named binder_x_89e6b5276c24a3bfa00ff8f973409589_7))
; xs : xs: Prims.list 'a {xs << top} (xs: Prims.list 'a {xs << top})
(declare-fun x_e349d4aa6670a58a5fdee398bb6dd8d5_8 () Term)
(declare-fun Tm_refine_f457c20a6c89e269d863064790f75d6a (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,79-147,104); use=Pulse.Common.fst(147,79-147,104)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_f457c20a6c89e269d863064790f75d6a @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f457c20a6c89e269d863064790f75d6a @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f457c20a6c89e269d863064790f75d6a))
  :named refinement_kinding_Tm_refine_f457c20a6c89e269d863064790f75d6a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,79-147,104); use=Pulse.Common.fst(147,79-147,104)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f457c20a6c89e269d863064790f75d6a @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3))
      ;; def=Pulse.Common.fst(147,93-147,102); use=Pulse.Common.fst(147,93-147,102)
      (Valid
       ;; def=Pulse.Common.fst(147,93-147,102); use=Pulse.Common.fst(147,93-147,102)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3)
        x_8c751e1de0db34f9a124e518c9c0f684_5
        @x1
        x_60781882dd45fd53f60023522f598d80_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f457c20a6c89e269d863064790f75d6a @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_f457c20a6c89e269d863064790f75d6a))
  :named refinement_interpretation_Tm_refine_f457c20a6c89e269d863064790f75d6a))
; haseq for Tm_refine_f457c20a6c89e269d863064790f75d6a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,79-147,104); use=Pulse.Common.fst(147,79-147,104)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f457c20a6c89e269d863064790f75d6a @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_565eb60ecc0b22575e270fb6c2a79af3_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f457c20a6c89e269d863064790f75d6a @u0 @u1))))
    :qid haseqTm_refine_f457c20a6c89e269d863064790f75d6a))
  :named haseqTm_refine_f457c20a6c89e269d863064790f75d6a))
; binder_x_e349d4aa6670a58a5fdee398bb6dd8d5_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_e349d4aa6670a58a5fdee398bb6dd8d5_8
   (Tm_refine_f457c20a6c89e269d863064790f75d6a uu___1548 uu___1546))
  :named binder_x_e349d4aa6670a58a5fdee398bb6dd8d5_8))
; ys : Prims.list 'b (Prims.list 'b)
(declare-fun x_38b07277e42a2582ee21a66108bcb23c_9 () Term)
; binder_x_38b07277e42a2582ee21a66108bcb23c_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_38b07277e42a2582ee21a66108bcb23c_9
   (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4))
  :named binder_x_38b07277e42a2582ee21a66108bcb23c_9))
; i : i: Prims.nat{i < FStar.List.Tot.Base.length xs} (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
(declare-fun x_ff61119c6015a1593ae116d43f4cd7da_10 () Term)
(declare-fun Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(147,120-147,144)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1))
  :named refinement_kinding_Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(147,120-147,144)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(147,127-147,142)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_565eb60ecc0b22575e270fb6c2a79af3_3
         x_e349d4aa6670a58a5fdee398bb6dd8d5_8)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 @u2)))
    :qid refinement_interpretation_Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1))
  :named refinement_interpretation_Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1))
; haseq for Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(147,120-147,144)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 @u0))))
    :qid haseqTm_refine_91f6f852d9097b0c00c6203c1d8fd0f1))
  :named haseqTm_refine_91f6f852d9097b0c00c6203c1d8fd0f1))
; binder_x_ff61119c6015a1593ae116d43f4cd7da_10
;;; Fact-ids: 
(assert
 (! (HasType
   x_ff61119c6015a1593ae116d43f4cd7da_10
   (Tm_refine_91f6f852d9097b0c00c6203c1d8fd0f1 uu___1548))
  :named binder_x_ff61119c6015a1593ae116d43f4cd7da_10))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Common.__lemma_map_opt_dec_index
 (Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.__lemma_map_opt_dec_index@tok (Universe Universe Universe) Term)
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
(declare-fun Tm_refine_724636934441b4b3bdaf17a0be7cbe50 (Universe Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(150,4-153,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 @u0 @u1 @u2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 @u0 @u1 @u2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_724636934441b4b3bdaf17a0be7cbe50))
  :named refinement_kinding_Tm_refine_724636934441b4b3bdaf17a0be7cbe50))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(150,4-153,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 @u2 @u3 @u4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(150,4-153,48)
      (=
       (Pulse.Common.map_opt_dec
        @u3
        @u2
        @u4
        x_565eb60ecc0b22575e270fb6c2a79af3_3
        x_59e5bd69275142c470ec4f36032c3141_4
        x_8c751e1de0db34f9a124e518c9c0f684_5
        x_60781882dd45fd53f60023522f598d80_6
        x_89e6b5276c24a3bfa00ff8f973409589_7
        x_e349d4aa6670a58a5fdee398bb6dd8d5_8)
       (FStar.Pervasives.Native.Some
        @u2
        (Prims.list @u2 x_59e5bd69275142c470ec4f36032c3141_4)
        x_38b07277e42a2582ee21a66108bcb23c_9))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 @u2 @u3 @u4)))
    :qid refinement_interpretation_Tm_refine_724636934441b4b3bdaf17a0be7cbe50))
  :named refinement_interpretation_Tm_refine_724636934441b4b3bdaf17a0be7cbe50))
; haseq for Tm_refine_724636934441b4b3bdaf17a0be7cbe50
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(150,4-153,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 @u0 @u1 @u2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 @u0 @u1 @u2))))
    :qid haseqTm_refine_724636934441b4b3bdaf17a0be7cbe50))
  :named haseqTm_refine_724636934441b4b3bdaf17a0be7cbe50))

(declare-fun Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 (Universe Universe Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(153,5-153,30)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 @u0 @u1 @u2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 @u0 @u1 @u2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_edafc3dd6229f18d8bcea96c5d301e05))
  :named refinement_kinding_Tm_refine_edafc3dd6229f18d8bcea96c5d301e05))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(153,5-153,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 @u2 @u3 @u4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(153,5-153,30)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3 @x5)))
      ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(153,5-153,30)
      ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(153,5-153,30)
      (or
       ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
       (Valid
        ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
        (Prims.precedes
         @u3
         @u3
         x_8c751e1de0db34f9a124e518c9c0f684_5
         x_8c751e1de0db34f9a124e518c9c0f684_5
         x_60781882dd45fd53f60023522f598d80_6
         x_60781882dd45fd53f60023522f598d80_6))
       ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
       (Valid
        ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3)
         (Prims.list @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3)
         @x5
         x_e349d4aa6670a58a5fdee398bb6dd8d5_8))
       ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(153,5-153,30)
       (and
        ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(153,5-153,30)
        (Valid
         ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(153,5-153,30)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3)
          (Prims.list @u2 x_565eb60ecc0b22575e270fb6c2a79af3_3)
          @x5
          x_e349d4aa6670a58a5fdee398bb6dd8d5_8))
        ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(153,5-153,30)
        (or
         ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
         (Valid
          ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
          (Prims.precedes
           @u4
           @u4
           (Prims.list @u4 x_59e5bd69275142c470ec4f36032c3141_4)
           (Prims.list @u4 x_59e5bd69275142c470ec4f36032c3141_4)
           @x6
           x_38b07277e42a2582ee21a66108bcb23c_9))
         ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(153,5-153,30)
         (and
          ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(153,5-153,30)
          (Valid
           ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(153,5-153,30)
           (Prims.op_Equals_Equals_Equals
            @u4
            (Prims.list @u4 x_59e5bd69275142c470ec4f36032c3141_4)
            (Prims.list @u4 x_59e5bd69275142c470ec4f36032c3141_4)
            @x6
            x_38b07277e42a2582ee21a66108bcb23c_9))
          ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
          (Valid
           ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,5-153,30)
           (Prims.precedes
            U_zero
            U_zero
            Prims.nat
            Prims.nat
            @x1
            x_ff61119c6015a1593ae116d43f4cd7da_10))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 @u2 @u3 @u4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_edafc3dd6229f18d8bcea96c5d301e05))
  :named refinement_interpretation_Tm_refine_edafc3dd6229f18d8bcea96c5d301e05))
; haseq for Tm_refine_edafc3dd6229f18d8bcea96c5d301e05
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(153,5-153,30)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 @u0 @u1 @u2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05 @u0 @u1 @u2 @x3 @x4))))
    :qid haseqTm_refine_edafc3dd6229f18d8bcea96c5d301e05))
  :named haseqTm_refine_edafc3dd6229f18d8bcea96c5d301e05))
; Encoding query formula : (forall (_: Prims.squash (Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys)).
;     (* - Could not prove post-condition *)
;     FStar.List.Tot.Base.index xs i << top /\
;     (forall (return_val: x: 'a{x << top}).
;         return_val == FStar.List.Tot.Base.index xs i ==>
;         (forall (any_result: FStar.Pervasives.Native.option 'b).
;             f (FStar.List.Tot.Base.index xs i) == any_result ==>
;             i < FStar.List.Tot.Base.length xs ==> i < FStar.List.Tot.Base.length ys))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys /\
;     (forall (pure_result: Prims.unit).
;         f (FStar.List.Tot.Base.index xs i) ==
;         FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index ys i) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~((xs, ys, i)._3 = 0) /\ ~(Cons? (xs, ys, i)._1 && Cons? (xs, ys, i)._2) ==> Prims.l_False) /\
;         (forall (b: Prims.list 'a) (b: Prims.list 'b).
;             (xs, ys, i) == (b, b, 0) ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~((xs, ys, i)._3 = 0) ==>
;           (forall (b: 'a) (b: Prims.list 'a) (b: 'b) (b: Prims.list 'b) (b: Prims.int).
;               (xs, ys, i) == (b :: b, b :: b, b) ==>
;               b << top /\
;               (forall (any_result: Prims.list 'a).
;                   b == any_result ==>
;                   i - 1 >= 0 /\ i - 1 < FStar.List.Tot.Base.length b /\
;                   (top << top \/ (b << xs \/ b === xs /\ (b << ys \/ b === ys /\ i - 1 << i))) /\
;                   (forall (return_val:
;                       i:
;                       (i: Prims.nat{i < FStar.List.Tot.Base.length b})
;                         {top << top \/ (b << xs \/ b === xs /\ (b << ys \/ b === ys /\ i << i))}).
;                       return_val == i - 1 ==>
;                       Pulse.Common.map_opt_dec top f b == FStar.Pervasives.Native.Some b /\
;                       (forall (pure_result: Prims.unit).
;                           f (FStar.List.Tot.Base.index b (i - 1)) ==
;                           FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index b (i - 1)) ==>
;                           k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __lemma_map_opt_dec_index’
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
    ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Tm_refine_724636934441b4b3bdaf17a0be7cbe50 uu___1547 uu___1548 uu___1546))
       ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(150,4-153,48)
       (and
        ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(149,21-149,37)
        (or
         label_1
         ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(150,4-153,48)
         (Valid
          ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(150,4-153,48)
          (Prims.precedes
           uu___1548
           uu___1546
           x_565eb60ecc0b22575e270fb6c2a79af3_3
           x_8c751e1de0db34f9a124e518c9c0f684_5
           (FStar.List.Tot.Base.index
            uu___1548
            x_565eb60ecc0b22575e270fb6c2a79af3_3
            x_e349d4aa6670a58a5fdee398bb6dd8d5_8
            x_ff61119c6015a1593ae116d43f4cd7da_10)
           x_60781882dd45fd53f60023522f598d80_6)))
        ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(150,4-153,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (Tm_refine_cc25e5941124bc6b921cc554677abeba uu___1548 uu___1546))
            ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(150,4-153,48)
            (=
             @x1
             (FStar.List.Tot.Base.index
              uu___1548
              x_565eb60ecc0b22575e270fb6c2a79af3_3
              x_e349d4aa6670a58a5fdee398bb6dd8d5_8
              x_ff61119c6015a1593ae116d43f4cd7da_10)))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(150,4-153,48)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.Pervasives.Native.option uu___1547 x_59e5bd69275142c470ec4f36032c3141_4))
               ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(150,4-153,48)
               (=
                (ApplyTT
                 x_89e6b5276c24a3bfa00ff8f973409589_7
                 (FStar.List.Tot.Base.index
                  uu___1548
                  x_565eb60ecc0b22575e270fb6c2a79af3_3
                  x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                  x_ff61119c6015a1593ae116d43f4cd7da_10))
                @x2)
               ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(150,4-153,48)
               (<
                (BoxInt_proj_0 x_ff61119c6015a1593ae116d43f4cd7da_10)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___1548
                  x_565eb60ecc0b22575e270fb6c2a79af3_3
                  x_e349d4aa6670a58a5fdee398bb6dd8d5_8))))
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(147,121-147,122)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(150,4-153,48)
               (<
                (BoxInt_proj_0 x_ff61119c6015a1593ae116d43f4cd7da_10)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___1547
                  x_59e5bd69275142c470ec4f36032c3141_4
                  x_38b07277e42a2582ee21a66108bcb23c_9)))))
             :qid @query.2)))
          :qid @query.1))))
      :qid @query))
    ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(150,4-153,48)
        (=
         (Pulse.Common.map_opt_dec
          uu___1548
          uu___1547
          uu___1546
          x_565eb60ecc0b22575e270fb6c2a79af3_3
          x_59e5bd69275142c470ec4f36032c3141_4
          x_8c751e1de0db34f9a124e518c9c0f684_5
          x_60781882dd45fd53f60023522f598d80_6
          x_89e6b5276c24a3bfa00ff8f973409589_7
          x_e349d4aa6670a58a5fdee398bb6dd8d5_8)
         (FStar.Pervasives.Native.Some
          uu___1547
          (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
          x_38b07277e42a2582ee21a66108bcb23c_9))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(150,4-153,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_3 (HasType @x1 Prims.unit))
            ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(150,4-153,48)
            (or
             label_4
             ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(150,4-153,48)
             (=
              (ApplyTT
               x_89e6b5276c24a3bfa00ff8f973409589_7
               (FStar.List.Tot.Base.index
                uu___1548
                x_565eb60ecc0b22575e270fb6c2a79af3_3
                x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                x_ff61119c6015a1593ae116d43f4cd7da_10))
              (FStar.Pervasives.Native.Some
               uu___1547
               x_59e5bd69275142c470ec4f36032c3141_4
               (FStar.List.Tot.Base.index
                uu___1547
                x_59e5bd69275142c470ec4f36032c3141_4
                x_38b07277e42a2582ee21a66108bcb23c_9
                x_ff61119c6015a1593ae116d43f4cd7da_10)))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(150,4-153,48)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(150,4-153,48)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(150,4-153,48)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(150,4-153,48)
             (ApplyTT @x0 @x1)))
          :qid @query.4)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(150,4-153,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(150,4-153,48)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(150,4-153,48)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(150,4-153,48)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(150,4-153,48)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(150,4-153,48)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.6)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(150,4-153,48)
          (and
           (implies
            ;; def=Pulse.Common.fst(151,6-152,21); use=Pulse.Common.fst(151,6-152,21)
            (and
             ;; def=Pulse.Common.fst(151,6-151,13); use=Pulse.Common.fst(151,6-151,13)
             (not
              ;; def=Pulse.Common.fst(151,6-151,13); use=Pulse.Common.fst(151,6-151,13)
              (=
               (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                uu___1548
                uu___1547
                U_zero
                (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                Prims.int
                (FStar.Pervasives.Native.Mktuple3
                 uu___1548
                 uu___1547
                 U_zero
                 (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                 (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                 Prims.int
                 x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                 x_38b07277e42a2582ee21a66108bcb23c_9
                 x_ff61119c6015a1593ae116d43f4cd7da_10))
               (BoxInt 0)))
             ;; def=Pulse.Common.fst(152,6-152,21); use=Pulse.Common.fst(152,6-152,21)
             (not
              ;; def=Pulse.Common.fst(152,6-152,21); use=Pulse.Common.fst(152,6-152,21)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1548
                 x_565eb60ecc0b22575e270fb6c2a79af3_3
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                  uu___1548
                  uu___1547
                  U_zero
                  (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                  (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                  Prims.int
                  (FStar.Pervasives.Native.Mktuple3
                   uu___1548
                   uu___1547
                   U_zero
                   (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                   (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                   Prims.int
                   x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                   x_38b07277e42a2582ee21a66108bcb23c_9
                   x_ff61119c6015a1593ae116d43f4cd7da_10))))
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1547
                 x_59e5bd69275142c470ec4f36032c3141_4
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                  uu___1548
                  uu___1547
                  U_zero
                  (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                  (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                  Prims.int
                  (FStar.Pervasives.Native.Mktuple3
                   uu___1548
                   uu___1547
                   U_zero
                   (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                   (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                   Prims.int
                   x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                   x_38b07277e42a2582ee21a66108bcb23c_9
                   x_ff61119c6015a1593ae116d43f4cd7da_10)))))))
            label_5)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4))
                  ;; def=Pulse.Common.fst(150,10-151,13); use=Pulse.Common.fst(150,10-151,13)
                  (=
                   (FStar.Pervasives.Native.Mktuple3
                    uu___1548
                    uu___1547
                    U_zero
                    (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                    (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                    Prims.int
                    x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                    x_38b07277e42a2582ee21a66108bcb23c_9
                    x_ff61119c6015a1593ae116d43f4cd7da_10)
                   (FStar.Pervasives.Native.Mktuple3
                    uu___1548
                    uu___1547
                    U_zero
                    (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                    (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                    Prims.int
                    @x2
                    @x3
                    (BoxInt 0))))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(150,4-153,48)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(150,4-153,48)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(150,4-153,48)
                     (ApplyTT @x1 @x4)))
                   :qid @query.9)))
                :qid @query.8)))
             :qid @query.7))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(150,4-153,48)
            (not
             ;; def=Pulse.Common.fst(151,6-151,13); use=Pulse.Common.fst(151,6-151,13)
             (=
              (FStar.Pervasives.Native.__proj__Mktuple3__item___3
               uu___1548
               uu___1547
               U_zero
               (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
               (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
               Prims.int
               (FStar.Pervasives.Native.Mktuple3
                uu___1548
                uu___1547
                U_zero
                (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                Prims.int
                x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                x_38b07277e42a2582ee21a66108bcb23c_9
                x_ff61119c6015a1593ae116d43f4cd7da_10))
              (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_565eb60ecc0b22575e270fb6c2a79af3_3)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3))
                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 x_59e5bd69275142c470ec4f36032c3141_4)
                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4))
                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(150,4-153,48)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.int)
                            ;; def=Pulse.Common.fst(150,10-152,21); use=Pulse.Common.fst(150,10-152,21)
                            (=
                             (FStar.Pervasives.Native.Mktuple3
                              uu___1548
                              uu___1547
                              U_zero
                              (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                              (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                              Prims.int
                              x_e349d4aa6670a58a5fdee398bb6dd8d5_8
                              x_38b07277e42a2582ee21a66108bcb23c_9
                              x_ff61119c6015a1593ae116d43f4cd7da_10)
                             (FStar.Pervasives.Native.Mktuple3
                              uu___1548
                              uu___1547
                              U_zero
                              (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                              (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                              Prims.int
                              (Prims.Cons uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3 @x2 @x3)
                              (Prims.Cons uu___1547 x_59e5bd69275142c470ec4f36032c3141_4 @x4 @x5)
                              @x6)))
                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(150,4-153,48)
                           (and
                            ;; def=Pulse.Common.fst(147,93-147,102); use=Pulse.Common.fst(153,37-153,39)
                            (or
                             label_6
                             ;; def=Pulse.Common.fst(147,93-147,102); use=Pulse.Common.fst(153,37-153,39)
                             (Valid
                              ;; def=Pulse.Common.fst(147,93-147,102); use=Pulse.Common.fst(153,37-153,39)
                              (Prims.precedes
                               uu___1548
                               uu___1546
                               (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                               x_8c751e1de0db34f9a124e518c9c0f684_5
                               @x3
                               x_60781882dd45fd53f60023522f598d80_6)))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(150,4-153,48)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3))
                                ;; def=Pulse.Common.fst(147,80-152,11); use=Pulse.Common.fst(150,4-153,48)
                                (= @x3 @x7))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(150,4-153,48)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(153,43-153,48)
                                (or
                                 label_7
                                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(153,43-153,48)
                                 (>=
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction
                                    x_ff61119c6015a1593ae116d43f4cd7da_10
                                    (BoxInt 1)))
                                  0))
                                ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(153,43-153,48)
                                (or
                                 label_8
                                 ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(153,43-153,48)
                                 (<
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction
                                    x_ff61119c6015a1593ae116d43f4cd7da_10
                                    (BoxInt 1)))
                                  (BoxInt_proj_0
                                   (FStar.List.Tot.Base.length
                                    uu___1548
                                    x_565eb60ecc0b22575e270fb6c2a79af3_3
                                    @x3))))
                                ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(153,43-153,48)
                                (or
                                 label_9
                                 ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                 (Valid
                                  ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                  (Prims.precedes
                                   uu___1546
                                   uu___1546
                                   x_8c751e1de0db34f9a124e518c9c0f684_5
                                   x_8c751e1de0db34f9a124e518c9c0f684_5
                                   x_60781882dd45fd53f60023522f598d80_6
                                   x_60781882dd45fd53f60023522f598d80_6))
                                 ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                 (Valid
                                  ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                  (Prims.precedes
                                   uu___1548
                                   uu___1548
                                   (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                                   (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                                   @x3
                                   x_e349d4aa6670a58a5fdee398bb6dd8d5_8))
                                 ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(153,43-153,48)
                                 (and
                                  ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(153,43-153,48)
                                  (Valid
                                   ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(153,43-153,48)
                                   (Prims.op_Equals_Equals_Equals
                                    uu___1548
                                    (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                                    (Prims.list uu___1548 x_565eb60ecc0b22575e270fb6c2a79af3_3)
                                    @x3
                                    x_e349d4aa6670a58a5fdee398bb6dd8d5_8))
                                  ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(153,43-153,48)
                                  (or
                                   ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                   (Valid
                                    ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                    (Prims.precedes
                                     uu___1547
                                     uu___1547
                                     (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                                     (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                                     @x5
                                     x_38b07277e42a2582ee21a66108bcb23c_9))
                                   ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(153,43-153,48)
                                   (and
                                    ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(153,43-153,48)
                                    (Valid
                                     ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(153,43-153,48)
                                     (Prims.op_Equals_Equals_Equals
                                      uu___1547
                                      (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                                      (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                                      @x5
                                      x_38b07277e42a2582ee21a66108bcb23c_9))
                                    ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                    (Valid
                                     ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(153,43-153,48)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      Prims.nat
                                      Prims.nat
                                      (Prims.op_Subtraction
                                       x_ff61119c6015a1593ae116d43f4cd7da_10
                                       (BoxInt 1))
                                      x_ff61119c6015a1593ae116d43f4cd7da_10))))))
                                ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(150,4-153,48)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Tm_refine_edafc3dd6229f18d8bcea96c5d301e05
                                      uu___1548
                                      uu___1546
                                      uu___1547
                                      @x3
                                      @x5))
                                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(150,4-153,48)
                                    (=
                                     @x8
                                     (Prims.op_Subtraction
                                      x_ff61119c6015a1593ae116d43f4cd7da_10
                                      (BoxInt 1))))
                                   ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(153,5-153,30)
                                   (and
                                    ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(153,5-153,30)
                                    (or
                                     label_10
                                     ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(153,5-153,30)
                                     (=
                                      (Pulse.Common.map_opt_dec
                                       uu___1548
                                       uu___1547
                                       uu___1546
                                       x_565eb60ecc0b22575e270fb6c2a79af3_3
                                       x_59e5bd69275142c470ec4f36032c3141_4
                                       x_8c751e1de0db34f9a124e518c9c0f684_5
                                       x_60781882dd45fd53f60023522f598d80_6
                                       x_89e6b5276c24a3bfa00ff8f973409589_7
                                       @x3)
                                      (FStar.Pervasives.Native.Some
                                       uu___1547
                                       (Prims.list uu___1547 x_59e5bd69275142c470ec4f36032c3141_4)
                                       @x5)))
                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(153,5-153,30)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.unit)
                                        ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(153,5-153,30)
                                        (=
                                         (ApplyTT
                                          x_89e6b5276c24a3bfa00ff8f973409589_7
                                          (FStar.List.Tot.Base.index
                                           uu___1548
                                           x_565eb60ecc0b22575e270fb6c2a79af3_3
                                           @x3
                                           (Prims.op_Subtraction
                                            x_ff61119c6015a1593ae116d43f4cd7da_10
                                            (BoxInt 1))))
                                         (FStar.Pervasives.Native.Some
                                          uu___1547
                                          x_59e5bd69275142c470ec4f36032c3141_4
                                          (FStar.List.Tot.Base.index
                                           uu___1547
                                           x_59e5bd69275142c470ec4f36032c3141_4
                                           @x5
                                           (Prims.op_Subtraction
                                            x_ff61119c6015a1593ae116d43f4cd7da_10
                                            (BoxInt 1))))))
                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(153,5-153,30)
                                       (Valid
                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(153,5-153,30)
                                        (ApplyTT @x1 @x9)))
                                      :qid @query.17))))
                                  :qid @query.16))))
                              :qid @query.15))))
                          :qid @query.14)))
                       :qid @query.13)))
                    :qid @query.12)))
                 :qid @query.11)))
              :qid @query.10)))))
         :qid @query.5)))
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

; QUERY ID: (Pulse.Common.__lemma_map_opt_dec_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1548 () Universe)
; universe local constant
(declare-fun uu___1547 () Universe)
; universe local constant
(declare-fun uu___1546 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun
 Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
 (Universe Universe Universe Term Term Term Term Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(147,35-153,48)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term))
   (! (HasType
     (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
      @u0
      @u1
      @u2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14
      @x15)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
        @u0
        @u1
        @u2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
  :named refinement_kinding_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(147,35-153,48)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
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
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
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
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(147,127-147,142)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x5 @x6)))
      ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(147,35-153,48)
      ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(147,35-153,48)
      (or
       ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
       (Valid
        ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
        (Prims.precedes @u3 @u3 @x7 @x8 @x9 @x10))
       ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(147,35-153,48)
       (and
        ;; def=Pulse.Common.fst(147,35-147,38); use=Pulse.Common.fst(147,35-147,38)
        (Valid
         ;; def=Pulse.Common.fst(147,35-147,38); use=Pulse.Common.fst(147,35-147,38)
         (Prims.op_Equals_Equals_Equals @u3 @x7 @x8 @x9 @x10))
        ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(147,80-153,48)
        (or
         ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
         (Valid
          ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
          (Prims.precedes @u2 @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x11) @x6 @x12))
         ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(147,80-153,48)
         (and
          ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(147,80-147,82)
          (Valid
           ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(147,80-147,82)
           (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x11) @x6 @x12))
          ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(147,106-153,48)
          (or
           ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
           (Valid
            ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
            (Prims.precedes @u4 @u4 (Prims.list @u4 @x13) (Prims.list @u4 @x14) @x15 @x16))
           ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(147,106-153,48)
           (and
            ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(147,106-147,108)
            (Valid
             ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(147,106-147,108)
             (Prims.op_Equals_Equals_Equals
              @u4
              (Prims.list @u4 @x13)
              (Prims.list @u4 @x14)
              @x15
              @x16))
            ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
            (Valid
             ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(150,4-153,48)
             (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x17))))))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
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
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17)))
    :qid refinement_interpretation_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
  :named refinement_interpretation_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
; haseq for Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(147,35-153,48)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
        @u0
        @u1
        @u2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
         @u0
         @u1
         @u2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15))))
    :qid haseqTm_refine_c98c0cce17c7ba34a8ac9662baf07148))
  :named haseqTm_refine_c98c0cce17c7ba34a8ac9662baf07148))
(declare-fun
 Tm_refine_a4424b519a00c07d4c0822c1e5835623
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(148,4-148,9)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
  :named refinement_kinding_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(148,4-148,9)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(148,4-148,9)
      (=
       (Pulse.Common.map_opt_dec @u3 @u2 @u4 @x5 @x6 @x7 @x8 @x9 @x10)
       (FStar.Pervasives.Native.Some @u2 (Prims.list @u2 @x6) @x11))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
  :named refinement_interpretation_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
; haseq for Tm_refine_a4424b519a00c07d4c0822c1e5835623
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(148,4-148,9)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_a4424b519a00c07d4c0822c1e5835623))
  :named haseqTm_refine_a4424b519a00c07d4c0822c1e5835623))


; Encoding query formula : forall ('a: Type) ('b: Type) ('z: Type) (top: 'z)
;   (f: (x: 'a{x << top} -> FStar.Pervasives.Native.option 'b)) (xs: Prims.list 'a {xs << top})
;   (ys: Prims.list 'b) (i: Prims.nat{i < FStar.List.Tot.Base.length xs}) ('a: Type) ('b: Type)
;   ('z: Type) (top: 'z) (f: (x: 'a{x << top} -> FStar.Pervasives.Native.option 'b))
;   (xs: Prims.list 'a {xs << top}) (ys: Prims.list 'b)
;   (i:
;   (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
;     {top << top \/ top === top /\ (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))})
;   (_: Prims.squash (Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys)).
;   (* - Could not prove post-condition *)
;   (i < FStar.List.Tot.Base.length xs /\
;     (top << top \/ top === top /\ (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))) ==>
;     i < FStar.List.Tot.Base.length xs) /\
;   (forall (any_result:
;       i:
;       (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
;         {top << top \/ top === top /\ (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))})
;     .
;       i == any_result ==>
;       (forall (any_result: 'a).
;           FStar.List.Tot.Base.index xs i == any_result ==>
;           FStar.List.Tot.Base.index xs i << top /\
;           (forall (return_val: x: 'a{x << top}).
;               return_val == FStar.List.Tot.Base.index xs i ==>
;               FStar.List.Tot.Base.index xs i == return_val ==>
;               (forall (any_result: FStar.Pervasives.Native.option 'b).
;                   f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                   i < FStar.List.Tot.Base.length xs /\
;                   (top << top \/
;                     top === top /\ (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))) ==>
;                   i < FStar.List.Tot.Base.length ys))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __lemma_map_opt_dec_index’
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
   ;; def=Pulse.Common.fst(147,0-153,48); use=Pulse.Common.fst(147,0-153,48)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term)
      (@x16 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1548))
       (HasType @x1 (Tm_type uu___1547))
       (HasType @x2 (Tm_type uu___1546))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca uu___1548 uu___1546 @x0 @x2 @x3 uu___1547 @x1))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1548 uu___1546 @x0 @x2 @x3))
       (HasType @x6 (Prims.list uu___1547 @x1))
       (HasType @x7 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___1548 @x0 @x5))
       (HasType @x8 (Tm_type uu___1548))
       (HasType @x9 (Tm_type uu___1547))
       (HasType @x10 (Tm_type uu___1546))
       (HasType @x11 @x10)
       (HasType
        @x12
        (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca uu___1548 uu___1546 @x8 @x10 @x11 uu___1547 @x9))
       (HasType @x13 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1548 uu___1546 @x8 @x10 @x11))
       (HasType @x14 (Prims.list uu___1547 @x9))
       (HasType
        @x15
        (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
         uu___1548
         uu___1546
         uu___1547
         @x8
         @x13
         @x10
         @x2
         @x11
         @x3
         @x0
         @x5
         @x9
         @x1
         @x14
         @x6
         @x7))
       (HasType
        @x16
        (Tm_refine_a4424b519a00c07d4c0822c1e5835623
         uu___1547
         uu___1548
         uu___1546
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(149,19-149,62)
      (and
       (implies
        ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,35-149,36)
        (and
         ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(149,35-149,36)
         (< (BoxInt_proj_0 @x15) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1548 @x8 @x13)))
         ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,35-149,36)
         ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,35-149,36)
         (or
          ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
          (Valid
           ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
           (Prims.precedes uu___1546 uu___1546 @x10 @x2 @x11 @x3))
          ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,35-149,36)
          (and
           ;; def=Pulse.Common.fst(147,35-147,38); use=Pulse.Common.fst(149,35-149,36)
           (Valid
            ;; def=Pulse.Common.fst(147,35-147,38); use=Pulse.Common.fst(149,35-149,36)
            (Prims.op_Equals_Equals_Equals uu___1546 @x10 @x2 @x11 @x3))
           ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(149,35-149,36)
           (or
            ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
            (Valid
             ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
             (Prims.precedes
              uu___1548
              uu___1548
              (Prims.list uu___1548 @x8)
              (Prims.list uu___1548 @x0)
              @x13
              @x5))
            ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(149,35-149,36)
            (and
             ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(149,35-149,36)
             (Valid
              ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(149,35-149,36)
              (Prims.op_Equals_Equals_Equals
               uu___1548
               (Prims.list uu___1548 @x8)
               (Prims.list uu___1548 @x0)
               @x13
               @x5))
             ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(149,35-149,36)
             (or
              ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
              (Valid
               ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
               (Prims.precedes
                uu___1547
                uu___1547
                (Prims.list uu___1547 @x9)
                (Prims.list uu___1547 @x1)
                @x14
                @x6))
              ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(149,35-149,36)
              (and
               ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(149,35-149,36)
               (Valid
                ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(149,35-149,36)
                (Prims.op_Equals_Equals_Equals
                 uu___1547
                 (Prims.list uu___1547 @x9)
                 (Prims.list uu___1547 @x1)
                 @x14
                 @x6))
               ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
               (Valid
                ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,35-149,36)
                (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x15 @x7)))))))))
        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(149,35-149,36)
        (or
         label_1
         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(149,35-149,36)
         (< (BoxInt_proj_0 @x15) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1548 @x8 @x13)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(149,19-149,62)
       (forall ((@x17 Term))
        (! (implies
          (and
           (HasType
            @x17
            (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
             uu___1548
             uu___1546
             uu___1547
             @x8
             @x13
             @x10
             @x2
             @x11
             @x3
             @x0
             @x5
             @x9
             @x1
             @x14
             @x6
             @x7))
           ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=Pulse.Common.fst(149,19-149,62)
           (= @x15 @x17))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(149,19-149,62)
          (forall ((@x18 Term))
           (! (implies
             (and
              (HasType @x18 @x8)
              ;; def=Pulse.Common.fst(147,48-149,37); use=Pulse.Common.fst(149,19-149,37)
              (= (FStar.List.Tot.Base.index uu___1548 @x8 @x13 @x15) @x18))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(149,19-149,62)
             (and
              ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(149,21-149,37)
              (or
               label_2
               ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(149,21-149,37)
               (Valid
                ;; def=Pulse.Common.fst(147,54-147,62); use=Pulse.Common.fst(149,21-149,37)
                (Prims.precedes
                 uu___1548
                 uu___1546
                 @x8
                 @x10
                 (FStar.List.Tot.Base.index uu___1548 @x8 @x13 @x15)
                 @x11)))
              ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(149,19-149,62)
              (forall ((@x19 Term))
               (! (implies
                 (and
                  (HasType
                   @x19
                   (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 uu___1548 uu___1546 @x8 @x10 @x11))
                  ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(149,19-149,62)
                  (= @x19 (FStar.List.Tot.Base.index uu___1548 @x8 @x13 @x15))
                  ;; def=Pulse.Common.fst(147,49-149,37); use=Pulse.Common.fst(149,19-149,62)
                  (= (FStar.List.Tot.Base.index uu___1548 @x8 @x13 @x15) @x19))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(149,19-149,62)
                 (forall ((@x20 Term))
                  (! (implies
                    (and
                     (HasType @x20 (FStar.Pervasives.Native.option uu___1547 @x9))
                     ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(149,19-149,62)
                     (= (ApplyTT @x12 (FStar.List.Tot.Base.index uu___1548 @x8 @x13 @x15)) @x20)
                     ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(149,60-149,61)
                     (<
                      (BoxInt_proj_0 @x15)
                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1548 @x8 @x13)))
                     ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,60-149,61)
                     ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,60-149,61)
                     (or
                      ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                      (Valid
                       ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                       (Prims.precedes uu___1546 uu___1546 @x10 @x2 @x11 @x3))
                      ;; def=Pulse.Common.fst(147,35-153,48); use=Pulse.Common.fst(149,60-149,61)
                      (and
                       ;; def=Pulse.Common.fst(147,35-147,38); use=Pulse.Common.fst(149,60-149,61)
                       (Valid
                        ;; def=Pulse.Common.fst(147,35-147,38); use=Pulse.Common.fst(149,60-149,61)
                        (Prims.op_Equals_Equals_Equals uu___1546 @x10 @x2 @x11 @x3))
                       ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(149,60-149,61)
                       (or
                        ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                        (Valid
                         ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                         (Prims.precedes
                          uu___1548
                          uu___1548
                          (Prims.list uu___1548 @x8)
                          (Prims.list uu___1548 @x0)
                          @x13
                          @x5))
                        ;; def=Pulse.Common.fst(147,80-153,48); use=Pulse.Common.fst(149,60-149,61)
                        (and
                         ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(149,60-149,61)
                         (Valid
                          ;; def=Pulse.Common.fst(147,80-147,82); use=Pulse.Common.fst(149,60-149,61)
                          (Prims.op_Equals_Equals_Equals
                           uu___1548
                           (Prims.list uu___1548 @x8)
                           (Prims.list uu___1548 @x0)
                           @x13
                           @x5))
                         ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(149,60-149,61)
                         (or
                          ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                          (Valid
                           ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                           (Prims.precedes
                            uu___1547
                            uu___1547
                            (Prims.list uu___1547 @x9)
                            (Prims.list uu___1547 @x1)
                            @x14
                            @x6))
                          ;; def=Pulse.Common.fst(147,106-153,48); use=Pulse.Common.fst(149,60-149,61)
                          (and
                           ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(149,60-149,61)
                           (Valid
                            ;; def=Pulse.Common.fst(147,106-147,108); use=Pulse.Common.fst(149,60-149,61)
                            (Prims.op_Equals_Equals_Equals
                             uu___1547
                             (Prims.list uu___1547 @x9)
                             (Prims.list uu___1547 @x1)
                             @x14
                             @x6))
                           ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                           (Valid
                            ;; def=Pulse.Common.fst(150,4-153,48); use=Pulse.Common.fst(149,60-149,61)
                            (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x15 @x7)))))))))
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(149,60-149,61)
                    (or
                     label_3
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(149,60-149,61)
                     (<
                      (BoxInt_proj_0 @x15)
                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1547 @x9 @x14)))))
                   :qid @query.4)))
                :qid @query.3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.__lemma_map_opt_dec_index, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_imp (Term Term) Term)
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; free var typing
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! ;; def=Prims.fst(186,11-186,16); use=Prims.fst(186,11-186,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_imp @x0 @x1) Prims.prop))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid typing_Prims.l_imp))
  :named typing_Prims.l_imp))
(push) ;; push{1
; universe local constant
(declare-fun uu___323 () Universe)
; universe local constant
(declare-fun uu___324 () Universe)
; universe local constant
(declare-fun uu___325 () Universe)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun
 Tm_refine_a4424b519a00c07d4c0822c1e5835623
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(156,20-156,51); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
  :named refinement_kinding_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(156,20-156,51); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Common.fst(156,20-156,51); use=Pulse.Common.fst(158,4-158,92)
      (=
       (Pulse.Common.map_opt_dec @u3 @u2 @u4 @x5 @x6 @x7 @x8 @x9 @x10)
       (FStar.Pervasives.Native.Some @u2 (Prims.list @u2 @x6) @x11))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
  :named refinement_interpretation_Tm_refine_a4424b519a00c07d4c0822c1e5835623))
; haseq for Tm_refine_a4424b519a00c07d4c0822c1e5835623
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(156,20-156,51); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_a4424b519a00c07d4c0822c1e5835623 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_a4424b519a00c07d4c0822c1e5835623))
  :named haseqTm_refine_a4424b519a00c07d4c0822c1e5835623))
(declare-fun Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(158,4-158,92)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b))
  :named refinement_kinding_Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x4 @x5)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u3 @x6 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b))
  :named refinement_interpretation_Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b))
; haseq for Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(158,4-158,92)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b))
  :named haseqTm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b))





; _: i: nat{i < L.length xs} -> prop
(declare-fun Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b (Universe Term Term) Term)
; kinding_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
  :named kinding_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u2 @x3 @x4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
  :named Pulse.Common_pre_typing_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
; interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u1 @x2 @x3))
     (and
      ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u1 @x2 @x3)))
    :qid Pulse.Common_interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
  :named Pulse.Common_interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))





(declare-fun
 Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9
 (Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(52,6-52,25); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9))
  :named refinement_kinding_Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(52,6-52,25); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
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
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Common.fst(158,4-158,92)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(158,4-158,92)
       (forall ((@x13 Term))
        (! (implies
          (and
           (HasType @x13 Prims.unit)
           ;; def=FStar.Classical.fsti(52,12-52,25); use=Pulse.Common.fst(158,4-158,92)
           (implies
            ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(158,4-158,92)
            (=
             (Pulse.Common.map_opt_dec @u3 @u2 @u4 @x5 @x6 @x7 @x8 @x9 @x10)
             (FStar.Pervasives.Native.Some @u2 (Prims.list @u2 @x6) @x11))
            ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(158,4-158,92)
            (=
             (ApplyTT @x9 (FStar.List.Tot.Base.index @u3 @x5 @x10 @x12))
             (FStar.Pervasives.Native.Some @u2 @x6 (FStar.List.Tot.Base.index @u2 @x6 @x11 @x12)))))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.Common.fst(158,4-158,92)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Common.fst(158,4-158,92)
           (= @x13 @x1)))
         :qid refinement_interpretation_Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9.1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9))
  :named refinement_interpretation_Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9))
; haseq for Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(52,6-52,25); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9))
  :named haseqTm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9))
; x: i: nat{i < L.length xs}   -> Lemma (ensures map_opt_dec top f xs == Some ys ==> f (L.index xs x) == Some (L.index ys x))
(declare-fun
 Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa
 (Universe Term Term Universe Universe Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa @u0 @x1 @x2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa @u0 @x1 @x2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid kinding_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa))
  :named kinding_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10 @x11))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10 @x11)))
    :qid Pulse.Common_pre_typing_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa))
  :named Pulse.Common_pre_typing_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa))
; interpretation_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9 @x10))
     (and
      ;; def=Pulse.Common.fst(147,120-147,144); use=Pulse.Common.fst(158,4-158,92)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3))
         (HasType
          (ApplyTT @x0 @x11)
          (Tm_refine_439e4bf4b7faf5f78b9fe7be4b9c48f9 @u4 @u1 @u5 @x2 @x6 @x7 @x8 @x9 @x3 @x10 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid Pulse.Common_interpretation_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :qid Pulse.Common_interpretation_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa))
  :named Pulse.Common_interpretation_Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa))




(declare-fun
 Tm_abs_dcb4d57b154d16217f4af43a6c3b1941
 (Universe Term Term Universe Term Term Term)
 Term)
; typing_Tm_abs_dcb4d57b154d16217f4af43a6c3b1941
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(158,53-158,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_dcb4d57b154d16217f4af43a6c3b1941 @u0 @x1 @x2 @u3 @x4 @x5 @x6)
     (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2))
    :pattern ((Tm_abs_dcb4d57b154d16217f4af43a6c3b1941 @u0 @x1 @x2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_dcb4d57b154d16217f4af43a6c3b1941))
  :named typing_Tm_abs_dcb4d57b154d16217f4af43a6c3b1941))
; interpretation_Tm_abs_dcb4d57b154d16217f4af43a6c3b1941
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(158,53-158,78)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_dcb4d57b154d16217f4af43a6c3b1941 @u1 @x2 @x3 @u4 @x5 @x6 @x7) @x0)
     (Prims.eq2
      @u4
      (FStar.Pervasives.Native.option @u4 @x5)
      (ApplyTT @x6 (FStar.List.Tot.Base.index @u1 @x2 @x3 @x0))
      (FStar.Pervasives.Native.Some @u4 @x5 (FStar.List.Tot.Base.index @u4 @x5 @x7 @x0))))
    :pattern ((ApplyTT (Tm_abs_dcb4d57b154d16217f4af43a6c3b1941 @u1 @x2 @x3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_dcb4d57b154d16217f4af43a6c3b1941))
  :named interpretation_Tm_abs_dcb4d57b154d16217f4af43a6c3b1941))



(declare-fun
 Tm_abs_d67996ecfb24e4b5b0c39f4344408c38
 (Universe Term Term Universe Term Universe Term Term Term Term)
 Term)
; typing_Tm_abs_d67996ecfb24e4b5b0c39f4344408c38
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(52,12-52,25); use=Pulse.Common.fst(158,38-158,51)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_d67996ecfb24e4b5b0c39f4344408c38 @u0 @x1 @x2 @u3 @x4 @u5 @x6 @x7 @x8 @x9)
     (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2))
    :pattern ((Tm_abs_d67996ecfb24e4b5b0c39f4344408c38 @u0 @x1 @x2 @u3 @x4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_d67996ecfb24e4b5b0c39f4344408c38))
  :named typing_Tm_abs_d67996ecfb24e4b5b0c39f4344408c38))
; interpretation_Tm_abs_d67996ecfb24e4b5b0c39f4344408c38
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(52,12-52,25); use=Pulse.Common.fst(158,38-158,51)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_d67996ecfb24e4b5b0c39f4344408c38 @u1 @x2 @x3 @u4 @x5 @u6 @x7 @x8 @x9 @x10) @x0)
     (Prims.l_imp
      (Prims.eq2
       @u4
       (FStar.Pervasives.Native.option @u4 (Prims.list @u4 @x5))
       (Pulse.Common.map_opt_dec @u1 @u4 @u6 @x2 @x5 @x7 @x8 @x9 @x3)
       (FStar.Pervasives.Native.Some @u4 (Prims.list @u4 @x5) @x10))
      (Prims.eq2
       @u4
       (FStar.Pervasives.Native.option @u4 @x5)
       (ApplyTT @x9 (FStar.List.Tot.Base.index @u1 @x2 @x3 @x0))
       (FStar.Pervasives.Native.Some @u4 @x5 (FStar.List.Tot.Base.index @u4 @x5 @x10 @x0)))))
    :pattern
     ((ApplyTT
       (Tm_abs_d67996ecfb24e4b5b0c39f4344408c38 @u1 @x2 @x3 @u4 @x5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_d67996ecfb24e4b5b0c39f4344408c38))
  :named interpretation_Tm_abs_d67996ecfb24e4b5b0c39f4344408c38))

; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   ('z: Type)
;   (top: 'z)
;   (f: (x: 'a{x << top} -> FStar.Pervasives.Native.option 'b))
;   (xs: Prims.list 'a {xs << top})
;   (ys: Prims.list 'b).
;   (forall (_: Prims.squash (Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys)).
;       (* - Could not prove post-condition *)
;       forall (i: Prims.nat{i < FStar.List.Tot.Base.length xs /\ i < FStar.List.Tot.Base.length ys}).
;         (i < FStar.List.Tot.Base.length xs /\ i < FStar.List.Tot.Base.length ys ==>
;           i < FStar.List.Tot.Base.length xs) /\
;         (forall (any_result:
;             i: Prims.nat{i < FStar.List.Tot.Base.length xs /\ i < FStar.List.Tot.Base.length ys}).
;             i == any_result ==>
;             (forall (any_result: 'a).
;                 FStar.List.Tot.Base.index xs i == any_result ==>
;                 FStar.List.Tot.Base.index xs i << top /\
;                 (forall (return_val: x: 'a{x << top}).
;                     return_val == FStar.List.Tot.Base.index xs i ==>
;                     FStar.List.Tot.Base.index xs i == return_val ==>
;                     (forall (any_result: FStar.Pervasives.Native.option 'b).
;                         f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                         i < FStar.List.Tot.Base.length xs /\ i < FStar.List.Tot.Base.length ys ==>
;                         i < FStar.List.Tot.Base.length ys))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys /\
;       (forall (pure_result: Prims.unit).
;           (forall (i:
;               Prims.nat{i < FStar.List.Tot.Base.length xs /\ i < FStar.List.Tot.Base.length ys}).
;               f (FStar.List.Tot.Base.index xs i) ==
;               FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index ys i)) ==>
;           p pure_result) ==>
;       (forall (x: i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;           (* - Could not prove post-condition *)
;           Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys ==>
;           FStar.List.Tot.Base.index xs x << top /\
;           (forall (return_val: x: 'a{x << top}).
;               return_val == FStar.List.Tot.Base.index xs x ==>
;               (forall (any_result: FStar.Pervasives.Native.option 'b).
;                   f (FStar.List.Tot.Base.index xs x) == any_result ==>
;                   x < FStar.List.Tot.Base.length xs ==> x < FStar.List.Tot.Base.length ys))) /\
;       (forall (any_result: (_: i: Prims.nat{i < FStar.List.Tot.Base.length xs} -> Prims.prop)).
;           (fun x ->
;               Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys ==>
;               f (FStar.List.Tot.Base.index xs x) ==
;               FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index ys x)) ==
;           any_result ==>
;           (forall (i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;               (* - Could not prove post-condition *)
;               FStar.List.Tot.Base.index xs i << top /\
;               (forall (return_val: x: 'a{x << top}).
;                   return_val == FStar.List.Tot.Base.index xs i ==>
;                   (forall (any_result: FStar.Pervasives.Native.option 'b).
;                       f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                       i < FStar.List.Tot.Base.length xs ==> i < FStar.List.Tot.Base.length ys))) /\
;           (forall (any_result: (_: i: Prims.nat{i < FStar.List.Tot.Base.length xs} -> Prims.prop)).
;               (fun i ->
;                   f (FStar.List.Tot.Base.index xs i) ==
;                   FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index ys i)) ==
;               any_result ==>
;               (forall (any_result:
;                   (x: i: Prims.nat{i < FStar.List.Tot.Base.length xs}
;                       -> FStar.Pervasives.Lemma
;                         (ensures
;                           Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys ==>
;                           f (FStar.List.Tot.Base.index xs x) ==
;                           FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index ys x))))
;                   (pure_result: Prims.unit).
;                   (forall (x: i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;                       Pulse.Common.map_opt_dec top f xs == FStar.Pervasives.Native.Some ys ==>
;                       f (FStar.List.Tot.Base.index xs x) ==
;                       FStar.Pervasives.Native.Some (FStar.List.Tot.Base.index ys x)) ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_map_opt_dec_index’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___323))
       (HasType @x1 (Tm_type uu___324))
       (HasType @x2 (Tm_type uu___325))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_f37a5a862fa7ffb179f3f27c85c815ca uu___323 uu___325 @x0 @x2 @x3 uu___324 @x1))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___323 uu___325 @x0 @x2 @x3))
       (HasType @x6 (Prims.list uu___324 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Common.fst(158,4-158,92); use=Pulse.Common.fst(158,4-158,92)
       (forall ((@x7 Term))
        (! (implies
          (HasType
           @x7
           (Tm_refine_a4424b519a00c07d4c0822c1e5835623
            uu___324
            uu___323
            uu___325
            @x0
            @x1
            @x2
            @x3
            @x4
            @x5
            @x6))
          ;; def=Pulse.Common.fst(157,19-157,72); use=Pulse.Common.fst(158,4-158,92)
          (forall ((@x8 Term))
           (! (implies
             (HasType
              @x8
              (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b uu___323 uu___324 @x0 @x5 @x1 @x6))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(158,4-158,92)
             (and
              (implies
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
               (and
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
                (< (BoxInt_proj_0 @x8) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___323 @x0 @x5)))
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
                (< (BoxInt_proj_0 @x8) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___324 @x1 @x6))))
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(157,45-157,46)
               (or
                label_1
                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
                (< (BoxInt_proj_0 @x8) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___323 @x0 @x5)))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,4-158,92)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType
                   @x9
                   (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b uu___323 uu___324 @x0 @x5 @x1 @x6))
                  ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=Pulse.Common.fst(158,4-158,92)
                  (= @x8 @x9))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,4-158,92)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 @x0)
                     ;; def=Pulse.Common.fst(155,42-157,47); use=Pulse.Common.fst(158,4-158,92)
                     (= (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8) @x10))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(158,4-158,92)
                    (and
                     ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(157,31-157,47)
                     (or
                      label_2
                      ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,4-158,92)
                      (Valid
                       ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,4-158,92)
                       (Prims.precedes
                        uu___323
                        uu___325
                        @x0
                        @x2
                        (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8)
                        @x3)))
                     ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(158,4-158,92)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType
                          @x11
                          (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 uu___323 uu___325 @x0 @x2 @x3))
                         ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(158,4-158,92)
                         (= @x11 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8))
                         ;; def=Pulse.Common.fst(155,43-157,47); use=Pulse.Common.fst(158,4-158,92)
                         (= (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8) @x11))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,4-158,92)
                        (forall ((@x12 Term))
                         (! (implies
                           (and
                            (HasType @x12 (FStar.Pervasives.Native.option uu___324 @x1))
                            ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(158,4-158,92)
                            (= (ApplyTT @x4 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8)) @x12)
                            ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
                            (<
                             (BoxInt_proj_0 @x8)
                             (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___323 @x0 @x5)))
                            ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
                            (<
                             (BoxInt_proj_0 @x8)
                             (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___324 @x1 @x6))))
                           ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(157,70-157,71)
                           (or
                            label_3
                            ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,4-158,92)
                            (<
                             (BoxInt_proj_0 @x8)
                             (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___324 @x1 @x6)))))
                          :qid @query.6)))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Common.fst(156,20-156,51); use=Pulse.Common.fst(158,4-158,92)
           (=
            (Pulse.Common.map_opt_dec uu___323 uu___324 uu___325 @x0 @x1 @x2 @x3 @x4 @x5)
            (FStar.Pervasives.Native.Some uu___324 (Prims.list uu___324 @x1) @x6))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(158,4-158,92)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_4 (HasType @x8 Prims.unit))
               ;; def=Pulse.Common.fst(157,19-157,72); use=Pulse.Common.fst(158,4-158,92)
               (forall ((@x9 Term))
                (! (implies
                  (HasType
                   @x9
                   (Tm_refine_3b7dcbfd750ef12bea8e5ce9f7f0726b uu___323 uu___324 @x0 @x5 @x1 @x6))
                  ;; def=Pulse.Common.fst(157,29-157,72); use=Pulse.Common.fst(158,4-158,92)
                  (or
                   label_5
                   ;; def=Pulse.Common.fst(157,29-157,72); use=Pulse.Common.fst(158,4-158,92)
                   (=
                    (ApplyTT @x4 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x9))
                    (FStar.Pervasives.Native.Some
                     uu___324
                     @x1
                     (FStar.List.Tot.Base.index uu___324 @x1 @x6 @x9)))))
                 :qid @query.9)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(158,4-158,92)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(158,4-158,92)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(158,4-158,92)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(158,4-158,92)
                (ApplyTT @x7 @x8)))
             :qid @query.8)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(158,4-158,92)
          (and
           ;; def=Pulse.Common.fst(158,4-158,92); use=Pulse.Common.fst(158,4-158,92)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___323 @x0 @x5))
               ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(158,38-158,51)
               (=
                (Pulse.Common.map_opt_dec uu___323 uu___324 uu___325 @x0 @x1 @x2 @x3 @x4 @x5)
                (FStar.Pervasives.Native.Some uu___324 (Prims.list uu___324 @x1) @x6)))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(158,38-158,51)
              (and
               ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,38-158,51)
               (or
                label_6
                ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,38-158,51)
                (Valid
                 ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,38-158,51)
                 (Prims.precedes
                  uu___323
                  uu___325
                  @x0
                  @x2
                  (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8)
                  @x3)))
               ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(158,38-158,51)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType
                    @x9
                    (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 uu___323 uu___325 @x0 @x2 @x3))
                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(158,38-158,51)
                   (= @x9 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,38-158,51)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 (FStar.Pervasives.Native.option uu___324 @x1))
                      ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(158,38-158,51)
                      (= (ApplyTT @x4 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x8)) @x10)
                      ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(158,38-158,51)
                      (<
                       (BoxInt_proj_0 @x8)
                       (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___323 @x0 @x5))))
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.Classical.fsti(52,23-52,24)
                     (or
                      label_7
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,38-158,51)
                      (<
                       (BoxInt_proj_0 @x8)
                       (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___324 @x1 @x6)))))
                    :qid @query.12)))
                 :qid @query.11))))
             :qid @query.10))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,4-158,92)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b uu___323 @x0 @x5))
               ;; def=FStar.Classical.fsti(52,12-196,31); use=Pulse.Common.fst(158,4-158,92)
               (=
                (Tm_abs_d67996ecfb24e4b5b0c39f4344408c38
                 uu___323
                 @x0
                 @x5
                 uu___324
                 @x1
                 uu___325
                 @x2
                 @x3
                 @x4
                 @x6)
                @x8))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(158,4-158,92)
              (and
               ;; def=Pulse.Common.fst(158,4-158,92); use=Pulse.Common.fst(158,4-158,92)
               (forall ((@x9 Term))
                (! (implies
                  (HasType @x9 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___323 @x0 @x5))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(158,53-158,78)
                  (and
                   ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,53-158,78)
                   (or
                    label_8
                    ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,53-158,78)
                    (Valid
                     ;; def=Pulse.Common.fst(155,48-155,56); use=Pulse.Common.fst(158,53-158,78)
                     (Prims.precedes
                      uu___323
                      uu___325
                      @x0
                      @x2
                      (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x9)
                      @x3)))
                   ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(158,53-158,78)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType
                        @x10
                        (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 uu___323 uu___325 @x0 @x2 @x3))
                       ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(158,53-158,78)
                       (= @x10 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x9)))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,53-158,78)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 (FStar.Pervasives.Native.option uu___324 @x1))
                          ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(158,53-158,78)
                          (= (ApplyTT @x4 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x9)) @x11)
                          ;; def=Pulse.Common.fst(147,127-147,142); use=Pulse.Common.fst(158,53-158,78)
                          (<
                           (BoxInt_proj_0 @x9)
                           (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___323 @x0 @x5))))
                         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(149,60-149,61)
                         (or
                          label_9
                          ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(158,53-158,78)
                          (<
                           (BoxInt_proj_0 @x9)
                           (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___324 @x1 @x6)))))
                        :qid @query.16)))
                     :qid @query.15))))
                 :qid @query.14))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,4-158,92)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b uu___323 @x0 @x5))
                   ;; def=FStar.Classical.fsti(49,11-49,12); use=Pulse.Common.fst(158,4-158,92)
                   (=
                    (Tm_abs_dcb4d57b154d16217f4af43a6c3b1941 uu___323 @x0 @x5 uu___324 @x1 @x4 @x6)
                    @x9))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(158,4-158,92)
                  (forall ((@x10 Term))
                   (! (implies
                     (HasType
                      @x10
                      (Tm_arrow_85606f6f4ac0747c0e09efb7d9bf3dfa
                       uu___323
                       @x0
                       @x5
                       uu___324
                       uu___325
                       @x1
                       @x2
                       @x3
                       @x4
                       @x6))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(158,14-158,26)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Prims.unit)
                         ;; def=FStar.Classical.fsti(197,12-197,32); use=Pulse.Common.fst(158,14-158,26)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType
                              @x12
                              (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___323 @x0 @x5))
                             ;; def=Pulse.Common.fst(148,20-148,51); use=Pulse.Common.fst(158,14-158,26)
                             (=
                              (Pulse.Common.map_opt_dec
                               uu___323
                               uu___324
                               uu___325
                               @x0
                               @x1
                               @x2
                               @x3
                               @x4
                               @x5)
                              (FStar.Pervasives.Native.Some uu___324 (Prims.list uu___324 @x1) @x6)))
                            ;; def=Pulse.Common.fst(149,19-149,62); use=Pulse.Common.fst(158,14-158,26)
                            (=
                             (ApplyTT @x4 (FStar.List.Tot.Base.index uu___323 @x0 @x5 @x12))
                             (FStar.Pervasives.Native.Some
                              uu___324
                              @x1
                              (FStar.List.Tot.Base.index uu___324 @x1 @x6 @x12))))
                           :qid @query.20)))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(158,14-158,26)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(158,14-158,26)
                         (ApplyTT @x7 @x11)))
                       :qid @query.19)))
                    :qid @query.18)))
                 :qid @query.17))))
             :qid @query.13))))
         :qid @query.7))))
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

; QUERY ID: (Pulse.Common.lemma_map_opt_dec_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Common.map_dec (Universe Universe Universe Term Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Common.map_dec.fuel_instrumented
 (Fuel Universe Universe Universe Term Term Term Term Term Term)
 Term)
; x: 'b{x << l} -> 'c
(declare-fun
 Tm_arrow_83c6adbd38688e5fe14370e0065f222d
 (Universe Universe Term Term Term Term Term Universe)
 Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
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
     (Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Pulse.Common.map_dec.fuel_instrumented MaxFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :pattern ((Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid @fuel_correspondence_Pulse.Common.map_dec.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Common.map_dec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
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
     (Pulse.Common.map_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Pulse.Common.map_dec.fuel_instrumented ZFuel @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :pattern
     ((Pulse.Common.map_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid @fuel_irrelevance_Pulse.Common.map_dec.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Common.map_dec.fuel_instrumented))
; interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_cf7adbe6a9ff5dc4a7286055437f378d @u1 @u2 @x3 @x4 @x5 @x6))
         (HasType (ApplyTT @x0 @x9) @x7))
        :pattern ((ApplyTT @x0 @x9))
        :qid Pulse.Common_interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid Pulse.Common_interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
  :named Pulse.Common_interpretation_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
; Equation for fuel-instrumented recursive function: Pulse.Common.map_dec
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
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
      (HasType @x7 @x4)
      (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u1 @x5 @x4 @x7))
      (HasType @x9 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u2 @u1 @x5 @x4 @x7 @x8 @x6 @u3)))
     (=
      (Pulse.Common.map_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (let ((@lb10 @x8))
       (ite
        (is-Prims.Nil @lb10)
        (Prims.Nil @u3 @x6)
        (ite
         (is-Prims.Cons @lb10)
         (Prims.Cons
          @u3
          @x6
          (ApplyTT @x9 (Prims.Cons_@hd @lb10))
          (Pulse.Common.map_dec.fuel_instrumented
           @u0
           @u1
           @u2
           @u3
           @x4
           @x5
           @x6
           @x7
           (Prims.Cons_@tl @lb10)
           @x9))
         Tm_unit)))))
    :weight 0
    :pattern
     ((Pulse.Common.map_dec.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_with_fuel_Pulse.Common.map_dec.fuel_instrumented))
  :named equation_with_fuel_Pulse.Common.map_dec.fuel_instrumented))
; kinding_Tm_arrow_83c6adbd38688e5fe14370e0065f222d
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,55-44,73); use=Pulse.Common.fst(44,55-44,73)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max @u7 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max @u7 @u0))))
    :qid kinding_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
  :named kinding_Tm_arrow_83c6adbd38688e5fe14370e0065f222d))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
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
      (HasType @x7 @x4)
      (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u2 @u1 @x5 @x4 @x7))
      (HasType @x9 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u2 @u1 @x5 @x4 @x7 @x8 @x6 @u3)))
     (HasType
      (Pulse.Common.map_dec.fuel_instrumented @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (Prims.list @u3 @x6)))
    :pattern ((Pulse.Common.map_dec.fuel_instrumented @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid token_correspondence_Pulse.Common.map_dec.fuel_instrumented))
  :named token_correspondence_Pulse.Common.map_dec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name Pulse.Common.map_dec; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(44,8-44,15); use=Pulse.Common.fst(44,8-44,15)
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x3)
      (HasType @x7 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u1 @u0 @x4 @x3 @x6))
      (HasType @x8 (Tm_arrow_83c6adbd38688e5fe14370e0065f222d @u1 @u0 @x4 @x3 @x6 @x7 @x5 @u2)))
     (HasType (Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8) (Prims.list @u2 @x5)))
    :pattern ((Pulse.Common.map_dec @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Common.map_dec))
  :named typing_Pulse.Common.map_dec))
(push) ;; push{1
; universe local constant
(declare-fun uu___927 () Universe)
; universe local constant
(declare-fun uu___926 () Universe)
; universe local constant
(declare-fun uu___925 () Universe)
; a : Type (Type)
(declare-fun x_7f0c392f69705f8288fe0b4bf3285f63_3 () Term)
; binder_x_7f0c392f69705f8288fe0b4bf3285f63_3
;;; Fact-ids: 
(assert
 (! (HasType x_7f0c392f69705f8288fe0b4bf3285f63_3 (Tm_type uu___927))
  :named binder_x_7f0c392f69705f8288fe0b4bf3285f63_3))
; b : Type (Type)
(declare-fun x_4127d9b290ec5ed7af8e3b5f089bbbff_4 () Term)
; binder_x_4127d9b290ec5ed7af8e3b5f089bbbff_4
;;; Fact-ids: 
(assert
 (! (HasType x_4127d9b290ec5ed7af8e3b5f089bbbff_4 (Tm_type uu___926))
  :named binder_x_4127d9b290ec5ed7af8e3b5f089bbbff_4))
; z : Type (Type)
(declare-fun x_a498a3acd53019e6dba825fbc9c8d0df_5 () Term)
; binder_x_a498a3acd53019e6dba825fbc9c8d0df_5
;;; Fact-ids: 
(assert
 (! (HasType x_a498a3acd53019e6dba825fbc9c8d0df_5 (Tm_type uu___925))
  :named binder_x_a498a3acd53019e6dba825fbc9c8d0df_5))
; top : z (z)
(declare-fun x_68c62e9bb77eb994af15e834f1471b70_6 () Term)
; binder_x_68c62e9bb77eb994af15e834f1471b70_6
;;; Fact-ids: 
(assert
 (! (HasType x_68c62e9bb77eb994af15e834f1471b70_6 x_a498a3acd53019e6dba825fbc9c8d0df_5)
  :named binder_x_68c62e9bb77eb994af15e834f1471b70_6))
; f : x: a{x << top} -> b (x: a{x << top} -> b)
(declare-fun x_cccb8be713361cfb794cb9bf1cae74ad_7 () Term)
(declare-fun Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,48-170,63); use=Pulse.Common.fst(170,48-170,63)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b))
  :named refinement_kinding_Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,48-170,63); use=Pulse.Common.fst(170,48-170,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_7f0c392f69705f8288fe0b4bf3285f63_3)
      ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(170,53-170,61)
      (Valid
       ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(170,53-170,61)
       (Prims.precedes
        @u2
        @u3
        x_7f0c392f69705f8288fe0b4bf3285f63_3
        x_a498a3acd53019e6dba825fbc9c8d0df_5
        @x1
        x_68c62e9bb77eb994af15e834f1471b70_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b))
  :named refinement_interpretation_Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b))
; haseq for Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,48-170,63); use=Pulse.Common.fst(170,48-170,63)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_7f0c392f69705f8288fe0b4bf3285f63_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u0 @u1))))
    :qid haseqTm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b))
  :named haseqTm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b))
; x: a{x << top} -> b
(declare-fun Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 (Universe Universe Universe) Term)
; kinding_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844))
  :named kinding_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844))
  :named Pulse.Common_pre_typing_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844))
; interpretation_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_7d1f603dcb7db5cb92d07d3fd041dd5b @u1 @u2))
         (HasType (ApplyTT @x0 @x4) x_4127d9b290ec5ed7af8e3b5f089bbbff_4))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844))
  :named Pulse.Common_interpretation_Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844))
; binder_x_cccb8be713361cfb794cb9bf1cae74ad_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_cccb8be713361cfb794cb9bf1cae74ad_7
   (Tm_arrow_80b7ff1bcf700d1bbf77c38f3c61e844 uu___927 uu___925 uu___926))
  :named binder_x_cccb8be713361cfb794cb9bf1cae74ad_7))
; xs : xs: Prims.list a {xs << top} (xs: Prims.list a {xs << top})
(declare-fun x_efa43fc59e8223b1b501d53dbe48897d_8 () Term)
(declare-fun Tm_refine_ec0d91634b1f62f62910c233281281f0 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,70-170,94); use=Pulse.Common.fst(170,70-170,94)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_ec0d91634b1f62f62910c233281281f0 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ec0d91634b1f62f62910c233281281f0 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ec0d91634b1f62f62910c233281281f0))
  :named refinement_kinding_Tm_refine_ec0d91634b1f62f62910c233281281f0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,70-170,94); use=Pulse.Common.fst(170,70-170,94)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ec0d91634b1f62f62910c233281281f0 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_7f0c392f69705f8288fe0b4bf3285f63_3))
      ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(170,83-170,92)
      (Valid
       ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(170,83-170,92)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_7f0c392f69705f8288fe0b4bf3285f63_3)
        x_a498a3acd53019e6dba825fbc9c8d0df_5
        @x1
        x_68c62e9bb77eb994af15e834f1471b70_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ec0d91634b1f62f62910c233281281f0 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_ec0d91634b1f62f62910c233281281f0))
  :named refinement_interpretation_Tm_refine_ec0d91634b1f62f62910c233281281f0))
; haseq for Tm_refine_ec0d91634b1f62f62910c233281281f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,70-170,94); use=Pulse.Common.fst(170,70-170,94)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ec0d91634b1f62f62910c233281281f0 @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_7f0c392f69705f8288fe0b4bf3285f63_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ec0d91634b1f62f62910c233281281f0 @u0 @u1))))
    :qid haseqTm_refine_ec0d91634b1f62f62910c233281281f0))
  :named haseqTm_refine_ec0d91634b1f62f62910c233281281f0))
; binder_x_efa43fc59e8223b1b501d53dbe48897d_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_efa43fc59e8223b1b501d53dbe48897d_8
   (Tm_refine_ec0d91634b1f62f62910c233281281f0 uu___927 uu___925))
  :named binder_x_efa43fc59e8223b1b501d53dbe48897d_8))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Common.lemma_map_dec_len
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.lemma_map_dec_len@tok (Universe Universe Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) forall (x: a). x << xs ==> x << top) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) == FStar.List.Tot.Base.length xs ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;         (xs == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? xs) ==>
;           (forall (b: a) (b: Prims.list a).
;               xs == b :: b ==>
;               b << top /\ (top << top \/ b << xs) /\
;               (forall (any_result: Prims.list a).
;                   b == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.length (Pulse.Common.map_dec top b f) ==
;                       FStar.List.Tot.Base.length b ==>
;                       k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_dec_len’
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
    ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(173,4-175,41)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Pulse.Common.fst(170,44-170,45); use=Pulse.Common.fst(173,4-175,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_7f0c392f69705f8288fe0b4bf3285f63_3)
           ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(173,4-175,41)
           (Valid
            ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(173,4-175,41)
            (Prims.precedes
             uu___927
             uu___927
             x_7f0c392f69705f8288fe0b4bf3285f63_3
             (Tm_refine_ec0d91634b1f62f62910c233281281f0 uu___927 uu___925)
             @x1
             x_efa43fc59e8223b1b501d53dbe48897d_8)))
          ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(170,44-170,45)
          (or
           label_1
           ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(173,4-175,41)
           (Valid
            ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(173,4-175,41)
            (Prims.precedes
             uu___927
             uu___925
             x_7f0c392f69705f8288fe0b4bf3285f63_3
             x_a498a3acd53019e6dba825fbc9c8d0df_5
             @x1
             x_68c62e9bb77eb994af15e834f1471b70_6))))
         :qid @query.1)))
      :qid @query))
    ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(173,4-175,41)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(173,4-175,41)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=Pulse.Common.fst(171,19-171,63); use=Pulse.Common.fst(173,4-175,41)
            (or
             label_3
             ;; def=Pulse.Common.fst(171,19-171,63); use=Pulse.Common.fst(173,4-175,41)
             (=
              (FStar.List.Tot.Base.length
               uu___926
               x_4127d9b290ec5ed7af8e3b5f089bbbff_4
               (Pulse.Common.map_dec
                uu___925
                uu___927
                uu___926
                x_a498a3acd53019e6dba825fbc9c8d0df_5
                x_7f0c392f69705f8288fe0b4bf3285f63_3
                x_4127d9b290ec5ed7af8e3b5f089bbbff_4
                x_68c62e9bb77eb994af15e834f1471b70_6
                x_efa43fc59e8223b1b501d53dbe48897d_8
                x_cccb8be713361cfb794cb9bf1cae74ad_7))
              (FStar.List.Tot.Base.length
               uu___927
               x_7f0c392f69705f8288fe0b4bf3285f63_3
               x_efa43fc59e8223b1b501d53dbe48897d_8))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(173,4-175,41)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(173,4-175,41)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(173,4-175,41)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(173,4-175,41)
             (ApplyTT @x0 @x1)))
          :qid @query.3)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(173,4-175,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(173,4-175,41)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(173,4-175,41)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(173,4-175,41)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(173,4-175,41)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(173,4-175,41)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.5)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(173,4-175,41)
          (and
           (implies
            ;; def=Pulse.Common.fst(170,71-170,73); use=Pulse.Common.fst(173,10-173,12)
            (and
             ;; def=Pulse.Common.fst(170,71-170,73); use=Pulse.Common.fst(173,10-173,12)
             (not
              ;; def=Pulse.Common.fst(170,71-170,73); use=Pulse.Common.fst(173,10-173,12)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___927
                x_7f0c392f69705f8288fe0b4bf3285f63_3
                x_efa43fc59e8223b1b501d53dbe48897d_8)))
             ;; def=Pulse.Common.fst(170,71-170,73); use=Pulse.Common.fst(173,10-173,12)
             (not
              ;; def=Pulse.Common.fst(170,71-170,73); use=Pulse.Common.fst(173,10-173,12)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___927
                x_7f0c392f69705f8288fe0b4bf3285f63_3
                x_efa43fc59e8223b1b501d53dbe48897d_8))))
            label_4)
           (implies
            ;; def=Pulse.Common.fst(170,71-174,8); use=Pulse.Common.fst(173,10-174,8)
            (=
             x_efa43fc59e8223b1b501d53dbe48897d_8
             (Prims.Nil uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(173,4-175,41)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(173,4-175,41)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(173,4-175,41)
                (ApplyTT @x1 @x2)))
              :qid @query.6)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(173,4-175,41)
            (not
             ;; def=Pulse.Common.fst(170,71-170,73); use=Pulse.Common.fst(173,10-173,12)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___927
               x_7f0c392f69705f8288fe0b4bf3285f63_3
               x_efa43fc59e8223b1b501d53dbe48897d_8)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(173,4-175,41)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_7f0c392f69705f8288fe0b4bf3285f63_3)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(173,4-175,41)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3))
                   ;; def=Pulse.Common.fst(170,71-175,11); use=Pulse.Common.fst(173,10-175,11)
                   (=
                    x_efa43fc59e8223b1b501d53dbe48897d_8
                    (Prims.Cons uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3 @x2 @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(173,4-175,41)
                  (and
                   ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(175,39-175,41)
                   (or
                    label_5
                    ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(175,39-175,41)
                    (Valid
                     ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(175,39-175,41)
                     (Prims.precedes
                      uu___927
                      uu___925
                      (Prims.list uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3)
                      x_a498a3acd53019e6dba825fbc9c8d0df_5
                      @x3
                      x_68c62e9bb77eb994af15e834f1471b70_6)))
                   ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(175,39-175,41)
                   (or
                    label_6
                    ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(175,39-175,41)
                    (Valid
                     ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(175,39-175,41)
                     (Prims.precedes
                      uu___925
                      uu___925
                      x_a498a3acd53019e6dba825fbc9c8d0df_5
                      x_a498a3acd53019e6dba825fbc9c8d0df_5
                      x_68c62e9bb77eb994af15e834f1471b70_6
                      x_68c62e9bb77eb994af15e834f1471b70_6))
                    ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(175,39-175,41)
                    (Valid
                     ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(175,39-175,41)
                     (Prims.precedes
                      uu___927
                      uu___927
                      (Prims.list uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3)
                      (Prims.list uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3)
                      @x3
                      x_efa43fc59e8223b1b501d53dbe48897d_8)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(173,4-175,41)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___927 x_7f0c392f69705f8288fe0b4bf3285f63_3))
                       ;; def=Pulse.Common.fst(170,71-175,11); use=Pulse.Common.fst(173,4-175,41)
                       (= @x3 @x4))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(175,15-175,32)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.unit)
                          ;; def=Pulse.Common.fst(171,19-171,63); use=Pulse.Common.fst(175,15-175,32)
                          (=
                           (FStar.List.Tot.Base.length
                            uu___926
                            x_4127d9b290ec5ed7af8e3b5f089bbbff_4
                            (Pulse.Common.map_dec
                             uu___925
                             uu___927
                             uu___926
                             x_a498a3acd53019e6dba825fbc9c8d0df_5
                             x_7f0c392f69705f8288fe0b4bf3285f63_3
                             x_4127d9b290ec5ed7af8e3b5f089bbbff_4
                             x_68c62e9bb77eb994af15e834f1471b70_6
                             @x3
                             x_cccb8be713361cfb794cb9bf1cae74ad_7))
                           (FStar.List.Tot.Base.length
                            uu___927
                            x_7f0c392f69705f8288fe0b4bf3285f63_3
                            @x3)))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(175,15-175,32)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(175,15-175,32)
                          (ApplyTT @x1 @x5)))
                        :qid @query.10)))
                     :qid @query.9))))
                 :qid @query.8)))
              :qid @query.7)))))
         :qid @query.4)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.lemma_map_dec_len, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___927 () Universe)
; universe local constant
(declare-fun uu___926 () Universe)
; universe local constant
(declare-fun uu___925 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; x: a{x << top} -> b
(declare-fun
 Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
 (Universe Universe Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (HasType
     (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u0 @u1 @x2 @x3 @x4 @x5 @u6)
     (Tm_type (U_max @u6 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u0 @u1 @x2 @x3 @x4 @x5 @u6)
       (Tm_type (U_max @u6 @u0))))
    :qid kinding_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
  :named kinding_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u2 @u3 @x4 @x5 @x6 @x7 @u8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u2 @u3 @x4 @x5 @x6 @x7 @u8)))
    :qid Pulse.Common_pre_typing_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
  :named Pulse.Common_pre_typing_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
; interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u1 @u2 @x3 @x4 @x5 @x6 @u7))
     (and
      ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u1 @u2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x8) @x6))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Common_interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u1 @u2 @x3 @x4 @x5 @x6 @u7)))
    :qid Pulse.Common_interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
  :named Pulse.Common_interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))



(declare-fun
 Tm_refine_3d56ef5e12704818c42eee71450068d4
 (Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(170,36-175,41)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3d56ef5e12704818c42eee71450068d4))
  :named refinement_kinding_Tm_refine_3d56ef5e12704818c42eee71450068d4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(170,36-175,41)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(170,83-170,92)
      (Valid
       ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(170,83-170,92)
       (Prims.precedes @u2 @u3 (Prims.list @u2 @x4) @x5 @x1 @x6))
      ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(170,36-175,41)
      ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(170,36-175,41)
      (or
       ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(173,4-175,41)
       (Valid
        ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(173,4-175,41)
        (Prims.precedes @u3 @u3 @x5 @x7 @x6 @x8))
       ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(170,36-175,41)
       (and
        ;; def=Pulse.Common.fst(170,36-170,39); use=Pulse.Common.fst(170,36-170,39)
        (Valid
         ;; def=Pulse.Common.fst(170,36-170,39); use=Pulse.Common.fst(170,36-170,39)
         (Prims.op_Equals_Equals_Equals @u3 @x5 @x7 @x6 @x8))
        ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(173,4-175,41)
        (Valid
         ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(173,4-175,41)
         (Prims.precedes @u2 @u2 (Prims.list @u2 @x4) (Prims.list @u2 @x9) @x1 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_3d56ef5e12704818c42eee71450068d4))
  :named refinement_interpretation_Tm_refine_3d56ef5e12704818c42eee71450068d4))
; haseq for Tm_refine_3d56ef5e12704818c42eee71450068d4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(170,36-175,41)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       @u0
       (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        @u0
        (Tm_refine_3d56ef5e12704818c42eee71450068d4 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_3d56ef5e12704818c42eee71450068d4))
  :named haseqTm_refine_3d56ef5e12704818c42eee71450068d4))



; Encoding query formula : forall (a: Type) (b: Type) (z: Type) (top: z) (f: (x: a{x << top} -> b))
;   (xs: Prims.list a {xs << top}) (a: Type) (b: Type) (z: Type) (top: z) (f: (x: a{x << top} -> b))
;   (xs: (xs: Prims.list a {xs << top}){top << top \/ top === top /\ xs << xs})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (xs << top /\ (top << top \/ top === top /\ xs << xs) ==> xs << top) /\
;   (forall (any_result: xs: (xs: Prims.list a {xs << top}){top << top \/ top === top /\ xs << xs}).
;       xs == any_result ==> (forall (x: a). x << xs ==> x << top))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_map_dec_len’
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
   ;; def=Pulse.Common.fst(170,0-175,41); use=Pulse.Common.fst(170,0-175,41)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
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
      (and
       (HasType @x0 (Tm_type uu___927))
       (HasType @x1 (Tm_type uu___926))
       (HasType @x2 (Tm_type uu___925))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 uu___927 uu___925 @x0 @x2 @x3 @x1 uu___926))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___927 uu___925 @x0 @x2 @x3))
       (HasType @x6 (Tm_type uu___927))
       (HasType @x7 (Tm_type uu___926))
       (HasType @x8 (Tm_type uu___925))
       (HasType @x9 @x8)
       (HasType
        @x10
        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 uu___927 uu___925 @x6 @x8 @x9 @x7 uu___926))
       (HasType
        @x11
        (Tm_refine_3d56ef5e12704818c42eee71450068d4 uu___927 uu___925 @x6 @x8 @x9 @x2 @x3 @x0 @x5))
       (HasType @x12 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(171,19-171,63)
      (and
       (implies
        ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(171,42-171,44)
        (and
         ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(171,42-171,44)
         (Valid
          ;; def=Pulse.Common.fst(170,83-170,92); use=Pulse.Common.fst(171,42-171,44)
          (Prims.precedes uu___927 uu___925 (Prims.list uu___927 @x6) @x8 @x11 @x9))
         ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(171,42-171,44)
         ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(171,42-171,44)
         (or
          ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(171,42-171,44)
          (Valid
           ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(171,42-171,44)
           (Prims.precedes uu___925 uu___925 @x8 @x2 @x9 @x3))
          ;; def=Pulse.Common.fst(170,36-175,41); use=Pulse.Common.fst(171,42-171,44)
          (and
           ;; def=Pulse.Common.fst(170,36-170,39); use=Pulse.Common.fst(171,42-171,44)
           (Valid
            ;; def=Pulse.Common.fst(170,36-170,39); use=Pulse.Common.fst(171,42-171,44)
            (Prims.op_Equals_Equals_Equals uu___925 @x8 @x2 @x9 @x3))
           ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(171,42-171,44)
           (Valid
            ;; def=Pulse.Common.fst(173,4-175,41); use=Pulse.Common.fst(171,42-171,44)
            (Prims.precedes
             uu___927
             uu___927
             (Prims.list uu___927 @x6)
             (Prims.list uu___927 @x0)
             @x11
             @x5)))))
        ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(171,42-171,44)
        (or
         label_1
         ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(171,42-171,44)
         (Valid
          ;; def=Pulse.Common.fst(44,38-44,46); use=Pulse.Common.fst(171,42-171,44)
          (Prims.precedes uu___927 uu___925 (Prims.list uu___927 @x6) @x8 @x11 @x9))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(171,19-171,63)
       (forall ((@x13 Term))
        (! (implies
          (and
           (HasType
            @x13
            (Tm_refine_3d56ef5e12704818c42eee71450068d4
             uu___927
             uu___925
             @x6
             @x8
             @x9
             @x2
             @x3
             @x0
             @x5))
           ;; def=Pulse.Common.fst(44,26-170,73); use=Pulse.Common.fst(171,19-171,63)
           (= @x11 @x13))
          ;; def=Pulse.Common.fst(171,45-171,46); use=Pulse.Common.fst(171,45-171,46)
          (forall ((@x14 Term))
           (! (implies
             (and
              (HasType @x14 @x6)
              ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(171,45-171,46)
              (Valid
               ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(171,45-171,46)
               (Prims.precedes
                uu___927
                uu___927
                @x6
                (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___927 uu___925 @x6 @x8 @x9)
                @x14
                @x11)))
             ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(171,45-171,46)
             (or
              label_2
              ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(171,45-171,46)
              (Valid
               ;; def=Pulse.Common.fst(170,53-170,61); use=Pulse.Common.fst(171,45-171,46)
               (Prims.precedes uu___927 uu___925 @x6 @x8 @x14 @x9))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.lemma_map_dec_len, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; x: a{x << top} -> b
(declare-fun
 Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
 (Universe Universe Term Term Term Term Universe)
 Term)
; interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
;;; Fact-ids: Name Pulse.Common.lemma_map_dec_len; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u1 @u2 @x3 @x4 @x5 @x6 @u7))
     (and
      ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 @u1 @u2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x8) @x6))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Common_interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u1 @u2 @x3 @x4 @x5 @x6 @u7)))
    :qid Pulse.Common_interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
  :named Pulse.Common_interpretation_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
; kinding_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
;;; Fact-ids: Name Pulse.Common.lemma_map_dec_len; Namespace Pulse.Common
(assert
 (! ;; def=Pulse.Common.fst(170,30-170,63); use=Pulse.Common.fst(170,48-170,68)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (HasType
     (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u0 @u1 @x2 @x3 @x4 @x5 @u6)
     (Tm_type (U_max @u6 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u0 @u1 @x2 @x3 @x4 @x5 @u6)
       (Tm_type (U_max @u6 @u0))))
    :qid kinding_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
  :named kinding_Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8))
; Lemma: Pulse.Common.lemma_map_dec_len
;;; Fact-ids: Name Pulse.Common.lemma_map_dec_len; Namespace Pulse.Common
(assert
 (! (forall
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
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 @x5)
      (HasType @x7 (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 @u0 @u2 @x3 @x5 @x6 @x4 @u1))
      (HasType @x8 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 @u0 @u2 @x3 @x5 @x6)))
     ;; def=Pulse.Common.fst(171,19-171,63); use=Pulse.Common.fst(171,19-171,63)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u1
       @x4
       (Pulse.Common.map_dec.fuel_instrumented ZFuel @u2 @u0 @u1 @x5 @x3 @x4 @x6 @x8 @x7))
      (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x3 @x8)))
    :pattern ((Pulse.Common.map_dec.fuel_instrumented ZFuel @u2 @u0 @u1 @x5 @x3 @x4 @x6 @x8 @x7))
    :qid lemma_Pulse.Common.lemma_map_dec_len))
  :named lemma_Pulse.Common.lemma_map_dec_len))
(push) ;; push{1
; universe local constant
(declare-fun uu___1449 () Universe)
; universe local constant
(declare-fun uu___1448 () Universe)
; universe local constant
(declare-fun uu___1447 () Universe)
; 'a : Type (Type)
(declare-fun x_cde7d358e49247c3801bce6de5033de8_3 () Term)
; binder_x_cde7d358e49247c3801bce6de5033de8_3
;;; Fact-ids: 
(assert
 (! (HasType x_cde7d358e49247c3801bce6de5033de8_3 (Tm_type uu___1449))
  :named binder_x_cde7d358e49247c3801bce6de5033de8_3))
; 'b : Type (Type)
(declare-fun x_a887fd6022fcf9ef29b07edf0bc5071d_4 () Term)
; binder_x_a887fd6022fcf9ef29b07edf0bc5071d_4
;;; Fact-ids: 
(assert
 (! (HasType x_a887fd6022fcf9ef29b07edf0bc5071d_4 (Tm_type uu___1448))
  :named binder_x_a887fd6022fcf9ef29b07edf0bc5071d_4))
; 'z : Type (Type)
(declare-fun x_bc045ce1b577808afbad898241f7719f_5 () Term)
; binder_x_bc045ce1b577808afbad898241f7719f_5
;;; Fact-ids: 
(assert
 (! (HasType x_bc045ce1b577808afbad898241f7719f_5 (Tm_type uu___1447))
  :named binder_x_bc045ce1b577808afbad898241f7719f_5))
; top : 'z ('z)
(declare-fun x_6ae16041b54591152b4110910cea86c3_6 () Term)
; binder_x_6ae16041b54591152b4110910cea86c3_6
;;; Fact-ids: 
(assert
 (! (HasType x_6ae16041b54591152b4110910cea86c3_6 x_bc045ce1b577808afbad898241f7719f_5)
  :named binder_x_6ae16041b54591152b4110910cea86c3_6))
; f : x: 'a{x << top} -> 'b (x: 'a{x << top} -> 'b)
(declare-fun x_15e2b648c6cec7e964ea7e5924b34001_7 () Term)
(declare-fun Tm_refine_e514d24f06d0450b2acd482b079dfce0 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,45-177,57); use=Pulse.Common.fst(177,45-177,57)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e514d24f06d0450b2acd482b079dfce0))
  :named refinement_kinding_Tm_refine_e514d24f06d0450b2acd482b079dfce0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,45-177,57); use=Pulse.Common.fst(177,45-177,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 x_cde7d358e49247c3801bce6de5033de8_3)
      ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(177,50-177,56)
      (Valid
       ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(177,50-177,56)
       (Prims.precedes
        @u2
        @u3
        x_cde7d358e49247c3801bce6de5033de8_3
        x_bc045ce1b577808afbad898241f7719f_5
        @x1
        x_6ae16041b54591152b4110910cea86c3_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_e514d24f06d0450b2acd482b079dfce0))
  :named refinement_interpretation_Tm_refine_e514d24f06d0450b2acd482b079dfce0))
; haseq for Tm_refine_e514d24f06d0450b2acd482b079dfce0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,45-177,57); use=Pulse.Common.fst(177,45-177,57)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u0 @u1)))
     (Valid (Prims.hasEq @u0 x_cde7d358e49247c3801bce6de5033de8_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u0 @u1))))
    :qid haseqTm_refine_e514d24f06d0450b2acd482b079dfce0))
  :named haseqTm_refine_e514d24f06d0450b2acd482b079dfce0))
; x: 'a{x << top} -> 'b
(declare-fun Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 (Universe Universe Universe) Term)
; kinding_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,45-177,62); use=Pulse.Common.fst(177,45-177,62)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 @u0 @u1 @u2) (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273))
  :named kinding_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,45-177,62); use=Pulse.Common.fst(177,45-177,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 @u2 @u3 @u4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273))
  :named Pulse.Common_pre_typing_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273))
; interpretation_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,45-177,62); use=Pulse.Common.fst(177,45-177,62)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 @u1 @u2 @u3))
     (and
      ;; def=Pulse.Common.fst(177,45-177,62); use=Pulse.Common.fst(177,45-177,62)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_e514d24f06d0450b2acd482b079dfce0 @u1 @u2))
         (HasType (ApplyTT @x0 @x4) x_a887fd6022fcf9ef29b07edf0bc5071d_4))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 @u1 @u2 @u3)))
    :qid Pulse.Common_interpretation_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273))
  :named Pulse.Common_interpretation_Tm_arrow_1ad4a82c12c64024c90b41cea53c2273))
; binder_x_15e2b648c6cec7e964ea7e5924b34001_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_15e2b648c6cec7e964ea7e5924b34001_7
   (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 uu___1449 uu___1447 uu___1448))
  :named binder_x_15e2b648c6cec7e964ea7e5924b34001_7))
; xs : xs: Prims.list 'a {xs << top} (xs: Prims.list 'a {xs << top})
(declare-fun x_f310e4060758517c837c21b66d2c0696_8 () Term)
(declare-fun Tm_refine_ec14d63b15fea0a8be3413fdecc25617 (Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,65-177,90); use=Pulse.Common.fst(177,65-177,90)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 @u0 @u1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 @u0 @u1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ec14d63b15fea0a8be3413fdecc25617))
  :named refinement_kinding_Tm_refine_ec14d63b15fea0a8be3413fdecc25617))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,65-177,90); use=Pulse.Common.fst(177,65-177,90)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_cde7d358e49247c3801bce6de5033de8_3))
      ;; def=Pulse.Common.fst(177,79-177,88); use=Pulse.Common.fst(177,79-177,88)
      (Valid
       ;; def=Pulse.Common.fst(177,79-177,88); use=Pulse.Common.fst(177,79-177,88)
       (Prims.precedes
        @u2
        @u3
        (Prims.list @u2 x_cde7d358e49247c3801bce6de5033de8_3)
        x_bc045ce1b577808afbad898241f7719f_5
        @x1
        x_6ae16041b54591152b4110910cea86c3_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_ec14d63b15fea0a8be3413fdecc25617))
  :named refinement_interpretation_Tm_refine_ec14d63b15fea0a8be3413fdecc25617))
; haseq for Tm_refine_ec14d63b15fea0a8be3413fdecc25617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,65-177,90); use=Pulse.Common.fst(177,65-177,90)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 @u0 @u1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_cde7d358e49247c3801bce6de5033de8_3))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 @u0 @u1))))
    :qid haseqTm_refine_ec14d63b15fea0a8be3413fdecc25617))
  :named haseqTm_refine_ec14d63b15fea0a8be3413fdecc25617))
; binder_x_f310e4060758517c837c21b66d2c0696_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_f310e4060758517c837c21b66d2c0696_8
   (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 uu___1449 uu___1447))
  :named binder_x_f310e4060758517c837c21b66d2c0696_8))
; ys : Prims.list 'b (Prims.list 'b)
(declare-fun x_912a70f7c524a429ab466239ecabfb67_9 () Term)
; binder_x_912a70f7c524a429ab466239ecabfb67_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_912a70f7c524a429ab466239ecabfb67_9
   (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4))
  :named binder_x_912a70f7c524a429ab466239ecabfb67_9))
; i : i: Prims.nat{i < FStar.List.Tot.Base.length xs} (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
(declare-fun x_1e90bd69b42f3c9d235bbcdbf453d5e2_10 () Term)
(declare-fun Tm_refine_3c327fc325075213334fcb960b8df283 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(177,106-177,130)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_3c327fc325075213334fcb960b8df283 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3c327fc325075213334fcb960b8df283 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3c327fc325075213334fcb960b8df283))
  :named refinement_kinding_Tm_refine_3c327fc325075213334fcb960b8df283))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(177,106-177,130)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c327fc325075213334fcb960b8df283 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(177,113-177,128)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_cde7d358e49247c3801bce6de5033de8_3
         x_f310e4060758517c837c21b66d2c0696_8)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c327fc325075213334fcb960b8df283 @u2)))
    :qid refinement_interpretation_Tm_refine_3c327fc325075213334fcb960b8df283))
  :named refinement_interpretation_Tm_refine_3c327fc325075213334fcb960b8df283))
; haseq for Tm_refine_3c327fc325075213334fcb960b8df283
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(177,106-177,130)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3c327fc325075213334fcb960b8df283 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3c327fc325075213334fcb960b8df283 @u0))))
    :qid haseqTm_refine_3c327fc325075213334fcb960b8df283))
  :named haseqTm_refine_3c327fc325075213334fcb960b8df283))
; binder_x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
;;; Fact-ids: 
(assert
 (! (HasType
   x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
   (Tm_refine_3c327fc325075213334fcb960b8df283 uu___1449))
  :named binder_x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Common.__lemma_map_dec_index
 (Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Common.__lemma_map_dec_index@tok (Universe Universe Universe) Term)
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




(declare-fun Tm_refine_4e3a612437b63779531abf47d44e7157 (Universe Universe Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(180,4-183,44)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_refine_4e3a612437b63779531abf47d44e7157 @u0 @u1 @u2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4e3a612437b63779531abf47d44e7157 @u0 @u1 @u2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4e3a612437b63779531abf47d44e7157))
  :named refinement_kinding_Tm_refine_4e3a612437b63779531abf47d44e7157))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(180,4-183,44)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4e3a612437b63779531abf47d44e7157 @u2 @u3 @u4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(180,4-183,44)
      (=
       x_912a70f7c524a429ab466239ecabfb67_9
       (Pulse.Common.map_dec
        @u3
        @u4
        @u2
        x_bc045ce1b577808afbad898241f7719f_5
        x_cde7d358e49247c3801bce6de5033de8_3
        x_a887fd6022fcf9ef29b07edf0bc5071d_4
        x_6ae16041b54591152b4110910cea86c3_6
        x_f310e4060758517c837c21b66d2c0696_8
        x_15e2b648c6cec7e964ea7e5924b34001_7))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4e3a612437b63779531abf47d44e7157 @u2 @u3 @u4)))
    :qid refinement_interpretation_Tm_refine_4e3a612437b63779531abf47d44e7157))
  :named refinement_interpretation_Tm_refine_4e3a612437b63779531abf47d44e7157))
; haseq for Tm_refine_4e3a612437b63779531abf47d44e7157
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(180,4-183,44)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4e3a612437b63779531abf47d44e7157 @u0 @u1 @u2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4e3a612437b63779531abf47d44e7157 @u0 @u1 @u2))))
    :qid haseqTm_refine_4e3a612437b63779531abf47d44e7157))
  :named haseqTm_refine_4e3a612437b63779531abf47d44e7157))

(declare-fun Tm_refine_aabed4578b75f0a22a4c237f73517ca6 (Universe Universe Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(183,5-183,26)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_aabed4578b75f0a22a4c237f73517ca6 @u0 @u1 @u2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_aabed4578b75f0a22a4c237f73517ca6 @u0 @u1 @u2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aabed4578b75f0a22a4c237f73517ca6))
  :named refinement_kinding_Tm_refine_aabed4578b75f0a22a4c237f73517ca6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(183,5-183,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aabed4578b75f0a22a4c237f73517ca6 @u2 @u3 @u4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(183,5-183,26)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 x_cde7d358e49247c3801bce6de5033de8_3 @x5)))
      ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(183,5-183,26)
      ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(183,5-183,26)
      (or
       ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
       (Valid
        ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
        (Prims.precedes
         @u3
         @u3
         x_bc045ce1b577808afbad898241f7719f_5
         x_bc045ce1b577808afbad898241f7719f_5
         x_6ae16041b54591152b4110910cea86c3_6
         x_6ae16041b54591152b4110910cea86c3_6))
       ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
       (Valid
        ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 x_cde7d358e49247c3801bce6de5033de8_3)
         (Prims.list @u2 x_cde7d358e49247c3801bce6de5033de8_3)
         @x5
         x_f310e4060758517c837c21b66d2c0696_8))
       ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(183,5-183,26)
       (and
        ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(183,5-183,26)
        (Valid
         ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(183,5-183,26)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 x_cde7d358e49247c3801bce6de5033de8_3)
          (Prims.list @u2 x_cde7d358e49247c3801bce6de5033de8_3)
          @x5
          x_f310e4060758517c837c21b66d2c0696_8))
        ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(183,5-183,26)
        (or
         ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
         (Valid
          ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
          (Prims.precedes
           @u4
           @u4
           (Prims.list @u4 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
           (Prims.list @u4 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
           @x6
           x_912a70f7c524a429ab466239ecabfb67_9))
         ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(183,5-183,26)
         (and
          ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(183,5-183,26)
          (Valid
           ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(183,5-183,26)
           (Prims.op_Equals_Equals_Equals
            @u4
            (Prims.list @u4 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
            (Prims.list @u4 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
            @x6
            x_912a70f7c524a429ab466239ecabfb67_9))
          ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
          (Valid
           ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,5-183,26)
           (Prims.precedes
            U_zero
            U_zero
            Prims.nat
            Prims.nat
            @x1
            x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_aabed4578b75f0a22a4c237f73517ca6 @u2 @u3 @u4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_aabed4578b75f0a22a4c237f73517ca6))
  :named refinement_interpretation_Tm_refine_aabed4578b75f0a22a4c237f73517ca6))
; haseq for Tm_refine_aabed4578b75f0a22a4c237f73517ca6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(183,5-183,26)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aabed4578b75f0a22a4c237f73517ca6 @u0 @u1 @u2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_aabed4578b75f0a22a4c237f73517ca6 @u0 @u1 @u2 @x3 @x4))))
    :qid haseqTm_refine_aabed4578b75f0a22a4c237f73517ca6))
  :named haseqTm_refine_aabed4578b75f0a22a4c237f73517ca6))
; Encoding query formula : (forall (x: 'a). x << xs ==> x << top) /\
; (forall (any_result: (x: 'a{x << top} -> 'b)).
;     f == any_result ==>
;     (forall (any_result: Prims.list 'b).
;         Pulse.Common.map_dec top xs f == any_result ==>
;         (forall (any_result: Prims.prop).
;             ys == Pulse.Common.map_dec top xs f == any_result ==>
;             (forall (x: 'a). x << xs ==> x << top) /\
;             (forall (_: Prims.squash (ys == Pulse.Common.map_dec top xs f)).
;                 (* - Could not prove post-condition *)
;                 FStar.List.Tot.Base.index xs i << top /\
;                 (forall (return_val: x: 'a{x << top}).
;                     return_val == FStar.List.Tot.Base.index xs i ==>
;                     (forall (any_result: 'b).
;                         f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                         i < FStar.List.Tot.Base.length xs ==> i < FStar.List.Tot.Base.length ys)))))
; ) /\
; (forall (p: Prims.pure_post Prims.unit).
;     ys == Pulse.Common.map_dec top xs f /\
;     (forall (pure_result: Prims.unit).
;         f (FStar.List.Tot.Base.index xs i) == FStar.List.Tot.Base.index ys i ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~((xs, ys, i)._3 = 0) /\ ~(Cons? (xs, ys, i)._1 && Cons? (xs, ys, i)._2) ==> Prims.l_False) /\
;         (forall (b: Prims.list 'a) (b: Prims.list 'b).
;             (xs, ys, i) == (b, b, 0) ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~((xs, ys, i)._3 = 0) ==>
;           (forall (b: 'a) (b: Prims.list 'a) (b: 'b) (b: Prims.list 'b) (b: Prims.int).
;               (xs, ys, i) == (b :: b, b :: b, b) ==>
;               b << top /\
;               (forall (any_result: Prims.list 'a).
;                   b == any_result ==>
;                   i - 1 >= 0 /\ i - 1 < FStar.List.Tot.Base.length b /\
;                   (top << top \/ (b << xs \/ b === xs /\ (b << ys \/ b === ys /\ i - 1 << i))) /\
;                   (forall (return_val:
;                       i:
;                       (i: Prims.nat{i < FStar.List.Tot.Base.length b})
;                         {top << top \/ (b << xs \/ b === xs /\ (b << ys \/ b === ys /\ i << i))}).
;                       return_val == i - 1 ==>
;                       b == Pulse.Common.map_dec top b f /\
;                       (forall (pure_result: Prims.unit).
;                           f (FStar.List.Tot.Base.index b (i - 1)) ==
;                           FStar.List.Tot.Base.index b (i - 1) ==>
;                           k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __lemma_map_dec_index’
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
   ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
   (and
    ;; def=Pulse.Common.fst(177,40-177,41); use=Pulse.Common.fst(180,4-183,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 x_cde7d358e49247c3801bce6de5033de8_3)
        ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(180,4-183,44)
        (Valid
         ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(180,4-183,44)
         (Prims.precedes
          uu___1449
          uu___1449
          x_cde7d358e49247c3801bce6de5033de8_3
          (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 uu___1449 uu___1447)
          @x0
          x_f310e4060758517c837c21b66d2c0696_8)))
       ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(177,40-177,41)
       (or
        label_1
        ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(180,4-183,44)
        (Valid
         ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(180,4-183,44)
         (Prims.precedes
          uu___1449
          uu___1447
          x_cde7d358e49247c3801bce6de5033de8_3
          x_bc045ce1b577808afbad898241f7719f_5
          @x0
          x_6ae16041b54591152b4110910cea86c3_6))))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(180,4-183,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_arrow_1ad4a82c12c64024c90b41cea53c2273 uu___1449 uu___1447 uu___1448))
        ;; def=Pulse.Common.fst(44,50-177,41); use=Pulse.Common.fst(180,4-183,44)
        (= x_15e2b648c6cec7e964ea7e5924b34001_7 @x0))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(180,4-183,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4))
           ;; def=Prims.fst(160,48-160,49); use=Pulse.Common.fst(180,4-183,44)
           (=
            (Pulse.Common.map_dec
             uu___1447
             uu___1449
             uu___1448
             x_bc045ce1b577808afbad898241f7719f_5
             x_cde7d358e49247c3801bce6de5033de8_3
             x_a887fd6022fcf9ef29b07edf0bc5071d_4
             x_6ae16041b54591152b4110910cea86c3_6
             x_f310e4060758517c837c21b66d2c0696_8
             x_15e2b648c6cec7e964ea7e5924b34001_7)
            @x1))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(180,4-183,44)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Common.fst(180,4-183,44)
              (=
               (Prims.eq2
                uu___1448
                (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                x_912a70f7c524a429ab466239ecabfb67_9
                (Pulse.Common.map_dec
                 uu___1447
                 uu___1449
                 uu___1448
                 x_bc045ce1b577808afbad898241f7719f_5
                 x_cde7d358e49247c3801bce6de5033de8_3
                 x_a887fd6022fcf9ef29b07edf0bc5071d_4
                 x_6ae16041b54591152b4110910cea86c3_6
                 x_f310e4060758517c837c21b66d2c0696_8
                 x_15e2b648c6cec7e964ea7e5924b34001_7))
               @x2))
             ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
             (and
              ;; def=Pulse.Common.fst(177,40-177,41); use=Pulse.Common.fst(180,4-183,44)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 x_cde7d358e49247c3801bce6de5033de8_3)
                  ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(180,4-183,44)
                  (Valid
                   ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(180,4-183,44)
                   (Prims.precedes
                    uu___1449
                    uu___1449
                    x_cde7d358e49247c3801bce6de5033de8_3
                    (Tm_refine_ec14d63b15fea0a8be3413fdecc25617 uu___1449 uu___1447)
                    @x3
                    x_f310e4060758517c837c21b66d2c0696_8)))
                 ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(177,40-177,41)
                 (or
                  label_2
                  ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(180,4-183,44)
                  (Valid
                   ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(180,4-183,44)
                   (Prims.precedes
                    uu___1449
                    uu___1447
                    x_cde7d358e49247c3801bce6de5033de8_3
                    x_bc045ce1b577808afbad898241f7719f_5
                    @x3
                    x_6ae16041b54591152b4110910cea86c3_6))))
                :qid @query.4))
              ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
              (forall ((@x3 Term))
               (! (implies
                 (HasType
                  @x3
                  (Tm_refine_4e3a612437b63779531abf47d44e7157 uu___1448 uu___1447 uu___1449))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(180,4-183,44)
                 (and
                  ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(179,21-179,37)
                  (or
                   label_3
                   ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(180,4-183,44)
                   (Valid
                    ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(180,4-183,44)
                    (Prims.precedes
                     uu___1449
                     uu___1447
                     x_cde7d358e49247c3801bce6de5033de8_3
                     x_bc045ce1b577808afbad898241f7719f_5
                     (FStar.List.Tot.Base.index
                      uu___1449
                      x_cde7d358e49247c3801bce6de5033de8_3
                      x_f310e4060758517c837c21b66d2c0696_8
                      x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)
                     x_6ae16041b54591152b4110910cea86c3_6)))
                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(180,4-183,44)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_refine_e514d24f06d0450b2acd482b079dfce0 uu___1449 uu___1447))
                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(180,4-183,44)
                      (=
                       @x4
                       (FStar.List.Tot.Base.index
                        uu___1449
                        x_cde7d358e49247c3801bce6de5033de8_3
                        x_f310e4060758517c837c21b66d2c0696_8
                        x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(180,4-183,44)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                         ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(180,4-183,44)
                         (=
                          (ApplyTT
                           x_15e2b648c6cec7e964ea7e5924b34001_7
                           (FStar.List.Tot.Base.index
                            uu___1449
                            x_cde7d358e49247c3801bce6de5033de8_3
                            x_f310e4060758517c837c21b66d2c0696_8
                            x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))
                          @x5)
                         ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(180,4-183,44)
                         (<
                          (BoxInt_proj_0 x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)
                          (BoxInt_proj_0
                           (FStar.List.Tot.Base.length
                            uu___1449
                            x_cde7d358e49247c3801bce6de5033de8_3
                            x_f310e4060758517c837c21b66d2c0696_8))))
                        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(177,107-177,108)
                        (or
                         label_4
                         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(180,4-183,44)
                         (<
                          (BoxInt_proj_0 x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)
                          (BoxInt_proj_0
                           (FStar.List.Tot.Base.length
                            uu___1448
                            x_a887fd6022fcf9ef29b07edf0bc5071d_4
                            x_912a70f7c524a429ab466239ecabfb67_9)))))
                       :qid @query.7)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.3)))
         :qid @query.2)))
      :qid @query.1))
    ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(180,4-183,44)
        (=
         x_912a70f7c524a429ab466239ecabfb67_9
         (Pulse.Common.map_dec
          uu___1447
          uu___1449
          uu___1448
          x_bc045ce1b577808afbad898241f7719f_5
          x_cde7d358e49247c3801bce6de5033de8_3
          x_a887fd6022fcf9ef29b07edf0bc5071d_4
          x_6ae16041b54591152b4110910cea86c3_6
          x_f310e4060758517c837c21b66d2c0696_8
          x_15e2b648c6cec7e964ea7e5924b34001_7))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(180,4-183,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_5 (HasType @x1 Prims.unit))
            ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(180,4-183,44)
            (or
             label_6
             ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(180,4-183,44)
             (=
              (ApplyTT
               x_15e2b648c6cec7e964ea7e5924b34001_7
               (FStar.List.Tot.Base.index
                uu___1449
                x_cde7d358e49247c3801bce6de5033de8_3
                x_f310e4060758517c837c21b66d2c0696_8
                x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))
              (FStar.List.Tot.Base.index
               uu___1448
               x_a887fd6022fcf9ef29b07edf0bc5071d_4
               x_912a70f7c524a429ab466239ecabfb67_9
               x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(180,4-183,44)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(180,4-183,44)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(180,4-183,44)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(180,4-183,44)
             (ApplyTT @x0 @x1)))
          :qid @query.9)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(180,4-183,44)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Common.fst(180,4-183,44)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(180,4-183,44)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Common.fst(180,4-183,44)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(180,4-183,44)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Common.fst(180,4-183,44)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.11)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(180,4-183,44)
          (and
           (implies
            ;; def=Pulse.Common.fst(181,6-182,21); use=Pulse.Common.fst(181,6-182,21)
            (and
             ;; def=Pulse.Common.fst(181,6-181,13); use=Pulse.Common.fst(181,6-181,13)
             (not
              ;; def=Pulse.Common.fst(181,6-181,13); use=Pulse.Common.fst(181,6-181,13)
              (=
               (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                uu___1449
                uu___1448
                U_zero
                (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                Prims.int
                (FStar.Pervasives.Native.Mktuple3
                 uu___1449
                 uu___1448
                 U_zero
                 (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                 (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                 Prims.int
                 x_f310e4060758517c837c21b66d2c0696_8
                 x_912a70f7c524a429ab466239ecabfb67_9
                 x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))
               (BoxInt 0)))
             ;; def=Pulse.Common.fst(182,6-182,21); use=Pulse.Common.fst(182,6-182,21)
             (not
              ;; def=Pulse.Common.fst(182,6-182,21); use=Pulse.Common.fst(182,6-182,21)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1449
                 x_cde7d358e49247c3801bce6de5033de8_3
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                  uu___1449
                  uu___1448
                  U_zero
                  (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                  (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                  Prims.int
                  (FStar.Pervasives.Native.Mktuple3
                   uu___1449
                   uu___1448
                   U_zero
                   (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                   (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                   Prims.int
                   x_f310e4060758517c837c21b66d2c0696_8
                   x_912a70f7c524a429ab466239ecabfb67_9
                   x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))))
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1448
                 x_a887fd6022fcf9ef29b07edf0bc5071d_4
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                  uu___1449
                  uu___1448
                  U_zero
                  (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                  (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                  Prims.int
                  (FStar.Pervasives.Native.Mktuple3
                   uu___1449
                   uu___1448
                   U_zero
                   (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                   (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                   Prims.int
                   x_f310e4060758517c837c21b66d2c0696_8
                   x_912a70f7c524a429ab466239ecabfb67_9
                   x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)))))))
            label_7)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4))
                  ;; def=Pulse.Common.fst(180,10-181,13); use=Pulse.Common.fst(180,10-181,13)
                  (=
                   (FStar.Pervasives.Native.Mktuple3
                    uu___1449
                    uu___1448
                    U_zero
                    (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                    (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                    Prims.int
                    x_f310e4060758517c837c21b66d2c0696_8
                    x_912a70f7c524a429ab466239ecabfb67_9
                    x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)
                   (FStar.Pervasives.Native.Mktuple3
                    uu___1449
                    uu___1448
                    U_zero
                    (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                    (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                    Prims.int
                    @x2
                    @x3
                    (BoxInt 0))))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(180,4-183,44)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(180,4-183,44)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=Pulse.Common.fst(180,4-183,44)
                     (ApplyTT @x1 @x4)))
                   :qid @query.14)))
                :qid @query.13)))
             :qid @query.12))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Common.fst(180,4-183,44)
            (not
             ;; def=Pulse.Common.fst(181,6-181,13); use=Pulse.Common.fst(181,6-181,13)
             (=
              (FStar.Pervasives.Native.__proj__Mktuple3__item___3
               uu___1449
               uu___1448
               U_zero
               (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
               (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
               Prims.int
               (FStar.Pervasives.Native.Mktuple3
                uu___1449
                uu___1448
                U_zero
                (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                Prims.int
                x_f310e4060758517c837c21b66d2c0696_8
                x_912a70f7c524a429ab466239ecabfb67_9
                x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))
              (BoxInt 0)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_cde7d358e49247c3801bce6de5033de8_3)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3))
                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4))
                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Common.fst(180,4-183,44)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.int)
                            ;; def=Pulse.Common.fst(180,10-182,21); use=Pulse.Common.fst(180,10-182,21)
                            (=
                             (FStar.Pervasives.Native.Mktuple3
                              uu___1449
                              uu___1448
                              U_zero
                              (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                              (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                              Prims.int
                              x_f310e4060758517c837c21b66d2c0696_8
                              x_912a70f7c524a429ab466239ecabfb67_9
                              x_1e90bd69b42f3c9d235bbcdbf453d5e2_10)
                             (FStar.Pervasives.Native.Mktuple3
                              uu___1449
                              uu___1448
                              U_zero
                              (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                              (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                              Prims.int
                              (Prims.Cons uu___1449 x_cde7d358e49247c3801bce6de5033de8_3 @x2 @x3)
                              (Prims.Cons uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4 @x4 @x5)
                              @x6)))
                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(180,4-183,44)
                           (and
                            ;; def=Pulse.Common.fst(177,79-177,88); use=Pulse.Common.fst(183,33-183,35)
                            (or
                             label_8
                             ;; def=Pulse.Common.fst(177,79-177,88); use=Pulse.Common.fst(183,33-183,35)
                             (Valid
                              ;; def=Pulse.Common.fst(177,79-177,88); use=Pulse.Common.fst(183,33-183,35)
                              (Prims.precedes
                               uu___1449
                               uu___1447
                               (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                               x_bc045ce1b577808afbad898241f7719f_5
                               @x3
                               x_6ae16041b54591152b4110910cea86c3_6)))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(180,4-183,44)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3))
                                ;; def=Pulse.Common.fst(177,66-182,11); use=Pulse.Common.fst(180,4-183,44)
                                (= @x3 @x7))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(180,4-183,44)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(183,39-183,44)
                                (or
                                 label_9
                                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Common.fst(183,39-183,44)
                                 (>=
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction
                                    x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
                                    (BoxInt 1)))
                                  0))
                                ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(183,39-183,44)
                                (or
                                 label_10
                                 ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(183,39-183,44)
                                 (<
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction
                                    x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
                                    (BoxInt 1)))
                                  (BoxInt_proj_0
                                   (FStar.List.Tot.Base.length
                                    uu___1449
                                    x_cde7d358e49247c3801bce6de5033de8_3
                                    @x3))))
                                ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(183,39-183,44)
                                (or
                                 label_11
                                 ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                 (Valid
                                  ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                  (Prims.precedes
                                   uu___1447
                                   uu___1447
                                   x_bc045ce1b577808afbad898241f7719f_5
                                   x_bc045ce1b577808afbad898241f7719f_5
                                   x_6ae16041b54591152b4110910cea86c3_6
                                   x_6ae16041b54591152b4110910cea86c3_6))
                                 ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                 (Valid
                                  ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                  (Prims.precedes
                                   uu___1449
                                   uu___1449
                                   (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                                   (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                                   @x3
                                   x_f310e4060758517c837c21b66d2c0696_8))
                                 ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(183,39-183,44)
                                 (and
                                  ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(183,39-183,44)
                                  (Valid
                                   ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(183,39-183,44)
                                   (Prims.op_Equals_Equals_Equals
                                    uu___1449
                                    (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                                    (Prims.list uu___1449 x_cde7d358e49247c3801bce6de5033de8_3)
                                    @x3
                                    x_f310e4060758517c837c21b66d2c0696_8))
                                  ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(183,39-183,44)
                                  (or
                                   ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                   (Valid
                                    ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                    (Prims.precedes
                                     uu___1448
                                     uu___1448
                                     (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                                     (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                                     @x5
                                     x_912a70f7c524a429ab466239ecabfb67_9))
                                   ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(183,39-183,44)
                                   (and
                                    ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(183,39-183,44)
                                    (Valid
                                     ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(183,39-183,44)
                                     (Prims.op_Equals_Equals_Equals
                                      uu___1448
                                      (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                                      (Prims.list uu___1448 x_a887fd6022fcf9ef29b07edf0bc5071d_4)
                                      @x5
                                      x_912a70f7c524a429ab466239ecabfb67_9))
                                    ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                    (Valid
                                     ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(183,39-183,44)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      Prims.nat
                                      Prims.nat
                                      (Prims.op_Subtraction
                                       x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
                                       (BoxInt 1))
                                      x_1e90bd69b42f3c9d235bbcdbf453d5e2_10))))))
                                ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(180,4-183,44)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Tm_refine_aabed4578b75f0a22a4c237f73517ca6
                                      uu___1449
                                      uu___1447
                                      uu___1448
                                      @x3
                                      @x5))
                                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(180,4-183,44)
                                    (=
                                     @x8
                                     (Prims.op_Subtraction
                                      x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
                                      (BoxInt 1))))
                                   ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(183,5-183,26)
                                   (and
                                    ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(183,5-183,26)
                                    (or
                                     label_12
                                     ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(183,5-183,26)
                                     (=
                                      @x5
                                      (Pulse.Common.map_dec
                                       uu___1447
                                       uu___1449
                                       uu___1448
                                       x_bc045ce1b577808afbad898241f7719f_5
                                       x_cde7d358e49247c3801bce6de5033de8_3
                                       x_a887fd6022fcf9ef29b07edf0bc5071d_4
                                       x_6ae16041b54591152b4110910cea86c3_6
                                       @x3
                                       x_15e2b648c6cec7e964ea7e5924b34001_7)))
                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(183,5-183,26)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.unit)
                                        ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(183,5-183,26)
                                        (=
                                         (ApplyTT
                                          x_15e2b648c6cec7e964ea7e5924b34001_7
                                          (FStar.List.Tot.Base.index
                                           uu___1449
                                           x_cde7d358e49247c3801bce6de5033de8_3
                                           @x3
                                           (Prims.op_Subtraction
                                            x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
                                            (BoxInt 1))))
                                         (FStar.List.Tot.Base.index
                                          uu___1448
                                          x_a887fd6022fcf9ef29b07edf0bc5071d_4
                                          @x5
                                          (Prims.op_Subtraction
                                           x_1e90bd69b42f3c9d235bbcdbf453d5e2_10
                                           (BoxInt 1)))))
                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(183,5-183,26)
                                       (Valid
                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(183,5-183,26)
                                        (ApplyTT @x1 @x9)))
                                      :qid @query.22))))
                                  :qid @query.21))))
                              :qid @query.20))))
                          :qid @query.19)))
                       :qid @query.18)))
                    :qid @query.17)))
                 :qid @query.16)))
              :qid @query.15)))))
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

; QUERY ID: (Pulse.Common.__lemma_map_dec_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1449 () Universe)
; universe local constant
(declare-fun uu___1448 () Universe)
; universe local constant
(declare-fun uu___1447 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun
 Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
 (Universe Universe Universe Term Term Term Term Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term))
   (! (HasType
     (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
      @u0
      @u1
      @u2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14
      @x15)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
        @u0
        @u1
        @u2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
  :named refinement_kinding_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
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
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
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
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(177,113-177,128)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x5 @x6)))
      ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
      ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
      (or
       ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
       (Valid
        ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
        (Prims.precedes @u3 @u3 @x7 @x8 @x9 @x10))
       ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
       (and
        ;; def=Pulse.Common.fst(177,31-177,34); use=Pulse.Common.fst(177,31-177,34)
        (Valid
         ;; def=Pulse.Common.fst(177,31-177,34); use=Pulse.Common.fst(177,31-177,34)
         (Prims.op_Equals_Equals_Equals @u3 @x7 @x8 @x9 @x10))
        ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(177,66-183,44)
        (or
         ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
         (Valid
          ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
          (Prims.precedes @u2 @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x11) @x6 @x12))
         ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(177,66-183,44)
         (and
          ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(177,66-177,68)
          (Valid
           ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(177,66-177,68)
           (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x5) (Prims.list @u2 @x11) @x6 @x12))
          ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(177,92-183,44)
          (or
           ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
           (Valid
            ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
            (Prims.precedes @u4 @u4 (Prims.list @u4 @x13) (Prims.list @u4 @x14) @x15 @x16))
           ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(177,92-183,44)
           (and
            ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(177,92-177,94)
            (Valid
             ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(177,92-177,94)
             (Prims.op_Equals_Equals_Equals
              @u4
              (Prims.list @u4 @x13)
              (Prims.list @u4 @x14)
              @x15
              @x16))
            ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
            (Valid
             ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(180,4-183,44)
             (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x17))))))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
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
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17)))
    :qid refinement_interpretation_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
  :named refinement_interpretation_Tm_refine_c98c0cce17c7ba34a8ac9662baf07148))
; haseq for Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
        @u0
        @u1
        @u2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
         @u0
         @u1
         @u2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15))))
    :qid haseqTm_refine_c98c0cce17c7ba34a8ac9662baf07148))
  :named haseqTm_refine_c98c0cce17c7ba34a8ac9662baf07148))




(declare-fun
 Tm_refine_3020b87800c1c2653e9ab19a2f954b6a
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(178,4-178,9)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3020b87800c1c2653e9ab19a2f954b6a))
  :named refinement_kinding_Tm_refine_3020b87800c1c2653e9ab19a2f954b6a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(178,4-178,9)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(178,4-178,9)
      (= @x5 (Pulse.Common.map_dec @u3 @u4 @u2 @x6 @x7 @x8 @x9 @x10 @x11))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_3020b87800c1c2653e9ab19a2f954b6a))
  :named refinement_interpretation_Tm_refine_3020b87800c1c2653e9ab19a2f954b6a))
; haseq for Tm_refine_3020b87800c1c2653e9ab19a2f954b6a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(178,4-178,9)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_3020b87800c1c2653e9ab19a2f954b6a))
  :named haseqTm_refine_3020b87800c1c2653e9ab19a2f954b6a))


; Encoding query formula : forall ('a: Type) ('b: Type) ('z: Type) (top: 'z) (f: (x: 'a{x << top} -> 'b))
;   (xs: Prims.list 'a {xs << top}) (ys: Prims.list 'b)
;   (i: Prims.nat{i < FStar.List.Tot.Base.length xs}) ('a: Type) ('b: Type) ('z: Type) (top: 'z)
;   (f: (x: 'a{x << top} -> 'b)) (xs: Prims.list 'a {xs << top}) (ys: Prims.list 'b)
;   (i:
;   (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
;     {top << top \/ top === top /\ (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))}).
;   (forall (x: 'a). x << xs ==> x << top) /\
;   (forall (any_result: (x: 'a{x << top} -> 'b)).
;       f == any_result ==>
;       (forall (any_result: Prims.list 'b).
;           Pulse.Common.map_dec top xs f == any_result ==>
;           (forall (any_result: Prims.prop).
;               ys == Pulse.Common.map_dec top xs f == any_result ==>
;               (forall (x: 'a). x << xs ==> x << top) /\
;               (forall (_: Prims.squash (ys == Pulse.Common.map_dec top xs f)).
;                   (* - Could not prove post-condition *)
;                   (i < FStar.List.Tot.Base.length xs /\
;                     (top << top \/
;                       top === top /\ (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))) ==>
;                     i < FStar.List.Tot.Base.length xs) /\
;                   (forall (any_result:
;                       i:
;                       (i: Prims.nat{i < FStar.List.Tot.Base.length xs})
;                         { top << top \/
;                           top === top /\
;                           (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i)) }).
;                       i == any_result ==>
;                       (forall (any_result: 'a).
;                           FStar.List.Tot.Base.index xs i == any_result ==>
;                           FStar.List.Tot.Base.index xs i << top /\
;                           (forall (return_val: x: 'a{x << top}).
;                               return_val == FStar.List.Tot.Base.index xs i ==>
;                               FStar.List.Tot.Base.index xs i == return_val ==>
;                               (forall (any_result: 'b).
;                                   f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                                   i < FStar.List.Tot.Base.length xs /\
;                                   (top << top \/
;                                     top === top /\
;                                     (xs << xs \/ xs === xs /\ (ys << ys \/ ys === ys /\ i << i))) ==>
;                                   i < FStar.List.Tot.Base.length ys))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __lemma_map_dec_index’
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
   ;; def=Pulse.Common.fst(177,0-183,44); use=Pulse.Common.fst(177,0-183,44)
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1449))
       (HasType @x1 (Tm_type uu___1448))
       (HasType @x2 (Tm_type uu___1447))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 uu___1449 uu___1447 @x0 @x2 @x3 @x1 uu___1448))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1449 uu___1447 @x0 @x2 @x3))
       (HasType @x6 (Prims.list uu___1448 @x1))
       (HasType @x7 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___1449 @x0 @x5))
       (HasType @x8 (Tm_type uu___1449))
       (HasType @x9 (Tm_type uu___1448))
       (HasType @x10 (Tm_type uu___1447))
       (HasType @x11 @x10)
       (HasType
        @x12
        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 uu___1449 uu___1447 @x8 @x10 @x11 @x9 uu___1448))
       (HasType @x13 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1449 uu___1447 @x8 @x10 @x11))
       (HasType @x14 (Prims.list uu___1448 @x9))
       (HasType
        @x15
        (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
         uu___1449
         uu___1447
         uu___1448
         @x8
         @x13
         @x10
         @x2
         @x11
         @x3
         @x0
         @x5
         @x9
         @x1
         @x14
         @x6
         @x7)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(177,31-183,44)
      (and
       ;; def=Pulse.Common.fst(178,41-178,42); use=Pulse.Common.fst(178,41-178,42)
       (forall ((@x16 Term))
        (! (implies
          (and
           (HasType @x16 @x8)
           ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(178,41-178,42)
           (Valid
            ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(178,41-178,42)
            (Prims.precedes
             uu___1449
             uu___1449
             @x8
             (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1449 uu___1447 @x8 @x10 @x11)
             @x16
             @x13)))
          ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(178,41-178,42)
          (or
           label_1
           ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(178,41-178,42)
           (Valid
            ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(178,41-178,42)
            (Prims.precedes uu___1449 uu___1447 @x8 @x10 @x16 @x11))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(177,31-183,44)
       (forall ((@x16 Term))
        (! (implies
          (and
           (HasType
            @x16
            (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
             uu___1449
             uu___1447
             @x8
             @x10
             @x11
             @x9
             uu___1448))
           ;; def=Pulse.Common.fst(44,50-177,41); use=Pulse.Common.fst(177,31-183,44)
           (= @x12 @x16))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(177,31-183,44)
          (forall ((@x17 Term))
           (! (implies
             (and
              (HasType @x17 (Prims.list uu___1448 @x9))
              ;; def=Prims.fst(160,48-160,49); use=Pulse.Common.fst(177,31-183,44)
              (=
               (Pulse.Common.map_dec uu___1447 uu___1449 uu___1448 @x10 @x8 @x9 @x11 @x13 @x12)
               @x17))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(177,31-183,44)
             (forall ((@x18 Term))
              (! (implies
                (and
                 (HasType @x18 Prims.prop)
                 ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Common.fst(177,31-183,44)
                 (=
                  (Prims.eq2
                   uu___1448
                   (Prims.list uu___1448 @x9)
                   @x14
                   (Pulse.Common.map_dec uu___1447 uu___1449 uu___1448 @x10 @x8 @x9 @x11 @x13 @x12))
                  @x18))
                ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
                (and
                 ;; def=Pulse.Common.fst(178,41-178,42); use=Pulse.Common.fst(179,19-179,55)
                 (forall ((@x19 Term))
                  (! (implies
                    (and
                     (HasType @x19 @x8)
                     ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(179,19-179,55)
                     (Valid
                      ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(179,19-179,55)
                      (Prims.precedes
                       uu___1449
                       uu___1449
                       @x8
                       (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___1449 uu___1447 @x8 @x10 @x11)
                       @x19
                       @x13)))
                    ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(178,41-178,42)
                    (or
                     label_2
                     ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(179,19-179,55)
                     (Valid
                      ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(179,19-179,55)
                      (Prims.precedes uu___1449 uu___1447 @x8 @x10 @x19 @x11))))
                   :qid @query.5))
                 ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(177,31-183,44)
                 (forall ((@x19 Term))
                  (! (implies
                    (HasType
                     @x19
                     (Tm_refine_3020b87800c1c2653e9ab19a2f954b6a
                      uu___1448
                      uu___1447
                      uu___1449
                      @x14
                      @x10
                      @x8
                      @x9
                      @x11
                      @x13
                      @x12))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(179,19-179,55)
                    (and
                     (implies
                      ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,35-179,36)
                      (and
                       ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(179,35-179,36)
                       (<
                        (BoxInt_proj_0 @x15)
                        (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1449 @x8 @x13)))
                       ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,35-179,36)
                       ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,35-179,36)
                       (or
                        ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                        (Valid
                         ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                         (Prims.precedes uu___1447 uu___1447 @x10 @x2 @x11 @x3))
                        ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,35-179,36)
                        (and
                         ;; def=Pulse.Common.fst(177,31-177,34); use=Pulse.Common.fst(179,35-179,36)
                         (Valid
                          ;; def=Pulse.Common.fst(177,31-177,34); use=Pulse.Common.fst(179,35-179,36)
                          (Prims.op_Equals_Equals_Equals uu___1447 @x10 @x2 @x11 @x3))
                         ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(179,35-179,36)
                         (or
                          ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                          (Valid
                           ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                           (Prims.precedes
                            uu___1449
                            uu___1449
                            (Prims.list uu___1449 @x8)
                            (Prims.list uu___1449 @x0)
                            @x13
                            @x5))
                          ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(179,35-179,36)
                          (and
                           ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(179,35-179,36)
                           (Valid
                            ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(179,35-179,36)
                            (Prims.op_Equals_Equals_Equals
                             uu___1449
                             (Prims.list uu___1449 @x8)
                             (Prims.list uu___1449 @x0)
                             @x13
                             @x5))
                           ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(179,35-179,36)
                           (or
                            ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                            (Valid
                             ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                             (Prims.precedes
                              uu___1448
                              uu___1448
                              (Prims.list uu___1448 @x9)
                              (Prims.list uu___1448 @x1)
                              @x14
                              @x6))
                            ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(179,35-179,36)
                            (and
                             ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(179,35-179,36)
                             (Valid
                              ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(179,35-179,36)
                              (Prims.op_Equals_Equals_Equals
                               uu___1448
                               (Prims.list uu___1448 @x9)
                               (Prims.list uu___1448 @x1)
                               @x14
                               @x6))
                             ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                             (Valid
                              ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,35-179,36)
                              (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x15 @x7)))))))))
                      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(179,35-179,36)
                      (or
                       label_3
                       ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(179,35-179,36)
                       (<
                        (BoxInt_proj_0 @x15)
                        (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1449 @x8 @x13)))))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(179,19-179,55)
                     (forall ((@x20 Term))
                      (! (implies
                        (and
                         (HasType
                          @x20
                          (Tm_refine_c98c0cce17c7ba34a8ac9662baf07148
                           uu___1449
                           uu___1447
                           uu___1448
                           @x8
                           @x13
                           @x10
                           @x2
                           @x11
                           @x3
                           @x0
                           @x5
                           @x9
                           @x1
                           @x14
                           @x6
                           @x7))
                         ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=Pulse.Common.fst(179,19-179,55)
                         (= @x15 @x20))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(179,19-179,55)
                        (forall ((@x21 Term))
                         (! (implies
                           (and
                            (HasType @x21 @x8)
                            ;; def=Pulse.Common.fst(177,45-179,37); use=Pulse.Common.fst(179,19-179,37)
                            (= (FStar.List.Tot.Base.index uu___1449 @x8 @x13 @x15) @x21))
                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(179,19-179,55)
                           (and
                            ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(179,21-179,37)
                            (or
                             label_4
                             ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(179,21-179,37)
                             (Valid
                              ;; def=Pulse.Common.fst(177,50-177,56); use=Pulse.Common.fst(179,21-179,37)
                              (Prims.precedes
                               uu___1449
                               uu___1447
                               @x8
                               @x10
                               (FStar.List.Tot.Base.index uu___1449 @x8 @x13 @x15)
                               @x11)))
                            ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(179,19-179,55)
                            (forall ((@x22 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x22
                                 (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703
                                  uu___1449
                                  uu___1447
                                  @x8
                                  @x10
                                  @x11))
                                ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(179,19-179,55)
                                (= @x22 (FStar.List.Tot.Base.index uu___1449 @x8 @x13 @x15))
                                ;; def=Pulse.Common.fst(177,45-179,37); use=Pulse.Common.fst(179,19-179,55)
                                (= (FStar.List.Tot.Base.index uu___1449 @x8 @x13 @x15) @x22))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(179,19-179,55)
                               (forall ((@x23 Term))
                                (! (implies
                                  (and
                                   (HasType @x23 @x9)
                                   ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(179,19-179,55)
                                   (=
                                    (ApplyTT
                                     @x12
                                     (FStar.List.Tot.Base.index uu___1449 @x8 @x13 @x15))
                                    @x23)
                                   ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(179,54-179,55)
                                   (<
                                    (BoxInt_proj_0 @x15)
                                    (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1449 @x8 @x13)))
                                   ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,54-179,55)
                                   ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,54-179,55)
                                   (or
                                    ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                    (Valid
                                     ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                     (Prims.precedes uu___1447 uu___1447 @x10 @x2 @x11 @x3))
                                    ;; def=Pulse.Common.fst(177,31-183,44); use=Pulse.Common.fst(179,54-179,55)
                                    (and
                                     ;; def=Pulse.Common.fst(177,31-177,34); use=Pulse.Common.fst(179,54-179,55)
                                     (Valid
                                      ;; def=Pulse.Common.fst(177,31-177,34); use=Pulse.Common.fst(179,54-179,55)
                                      (Prims.op_Equals_Equals_Equals uu___1447 @x10 @x2 @x11 @x3))
                                     ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(179,54-179,55)
                                     (or
                                      ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                      (Valid
                                       ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                       (Prims.precedes
                                        uu___1449
                                        uu___1449
                                        (Prims.list uu___1449 @x8)
                                        (Prims.list uu___1449 @x0)
                                        @x13
                                        @x5))
                                      ;; def=Pulse.Common.fst(177,66-183,44); use=Pulse.Common.fst(179,54-179,55)
                                      (and
                                       ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(179,54-179,55)
                                       (Valid
                                        ;; def=Pulse.Common.fst(177,66-177,68); use=Pulse.Common.fst(179,54-179,55)
                                        (Prims.op_Equals_Equals_Equals
                                         uu___1449
                                         (Prims.list uu___1449 @x8)
                                         (Prims.list uu___1449 @x0)
                                         @x13
                                         @x5))
                                       ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(179,54-179,55)
                                       (or
                                        ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                        (Valid
                                         ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                         (Prims.precedes
                                          uu___1448
                                          uu___1448
                                          (Prims.list uu___1448 @x9)
                                          (Prims.list uu___1448 @x1)
                                          @x14
                                          @x6))
                                        ;; def=Pulse.Common.fst(177,92-183,44); use=Pulse.Common.fst(179,54-179,55)
                                        (and
                                         ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(179,54-179,55)
                                         (Valid
                                          ;; def=Pulse.Common.fst(177,92-177,94); use=Pulse.Common.fst(179,54-179,55)
                                          (Prims.op_Equals_Equals_Equals
                                           uu___1448
                                           (Prims.list uu___1448 @x9)
                                           (Prims.list uu___1448 @x1)
                                           @x14
                                           @x6))
                                         ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                         (Valid
                                          ;; def=Pulse.Common.fst(180,4-183,44); use=Pulse.Common.fst(179,54-179,55)
                                          (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x15 @x7)))))))))
                                  ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(179,54-179,55)
                                  (or
                                   label_5
                                   ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(179,54-179,55)
                                   (<
                                    (BoxInt_proj_0 @x15)
                                    (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1448 @x9 @x14)))))
                                 :qid @query.10)))
                              :qid @query.9))))
                          :qid @query.8)))
                       :qid @query.7))))
                   :qid @query.6))))
               :qid @query.4)))
            :qid @query.3)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Common.__lemma_map_dec_index, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___332 () Universe)
; universe local constant
(declare-fun uu___333 () Universe)
; universe local constant
(declare-fun uu___334 () Universe)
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






(declare-fun
 Tm_refine_ee5398e6849c79f849a48138a3541e38
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(187,4-187,104)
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
   (! (HasType
     (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ee5398e6849c79f849a48138a3541e38))
  :named refinement_kinding_Tm_refine_ee5398e6849c79f849a48138a3541e38))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x5 @x6)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u3
         @x7
         (Pulse.Common.map_dec @u4 @u2 @u3 @x8 @x5 @x7 @x9 @x6 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_ee5398e6849c79f849a48138a3541e38))
  :named refinement_interpretation_Tm_refine_ee5398e6849c79f849a48138a3541e38))
; haseq for Tm_refine_ee5398e6849c79f849a48138a3541e38
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(187,4-187,104)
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
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_ee5398e6849c79f849a48138a3541e38))
  :named haseqTm_refine_ee5398e6849c79f849a48138a3541e38))
















; _: i: nat{i < L.length xs} -> prop
(declare-fun Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b (Universe Term Term) Term)
; kinding_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(187,4-187,104)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
  :named kinding_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(187,4-187,104)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u2 @x3 @x4)))
    :qid Pulse.Common_pre_typing_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
  :named Pulse.Common_pre_typing_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
; interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(187,4-187,104)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u1 @x2 @x3))
     (and
      ;; def=Pulse.Common.fst(177,106-177,130); use=Pulse.Common.fst(187,4-187,104)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Common_interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u1 @x2 @x3)))
    :qid Pulse.Common_interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))
  :named Pulse.Common_interpretation_Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b))


















(declare-fun
 Tm_refine_5b7ef0805b437dbfca6e680395cc7525
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,4-179,56); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5b7ef0805b437dbfca6e680395cc7525))
  :named refinement_kinding_Tm_refine_5b7ef0805b437dbfca6e680395cc7525))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,4-179,56); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Common.fst(187,4-187,104)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Common.fst(187,4-187,104)
       (forall ((@x12 Term))
        (! (implies
          (and
           (HasType @x12 Prims.unit)
           ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(187,4-187,104)
           (=
            (ApplyTT @x5 (FStar.List.Tot.Base.index @u3 @x6 @x7 @x8))
            (FStar.List.Tot.Base.index
             @u2
             @x9
             (Pulse.Common.map_dec @u4 @u3 @u2 @x10 @x6 @x9 @x11 @x7 @x5)
             @x8)))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.Common.fst(187,4-187,104)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Common.fst(187,4-187,104)
           (= @x12 @x1)))
         :qid refinement_interpretation_Tm_refine_5b7ef0805b437dbfca6e680395cc7525.1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_5b7ef0805b437dbfca6e680395cc7525))
  :named refinement_interpretation_Tm_refine_5b7ef0805b437dbfca6e680395cc7525))
; haseq for Tm_refine_5b7ef0805b437dbfca6e680395cc7525
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,4-179,56); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_5b7ef0805b437dbfca6e680395cc7525))
  :named haseqTm_refine_5b7ef0805b437dbfca6e680395cc7525))
; i: nat{i < L.length xs} -> Lemma (ensures f (L.index xs i) == L.index (map_dec top xs f) i)
(declare-fun
 Tm_arrow_e3190038bf704715834eb23b369831e1
 (Universe Term Term Universe Universe Term Term Term Term)
 Term)
; kinding_Tm_arrow_e3190038bf704715834eb23b369831e1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-179,56); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_arrow_e3190038bf704715834eb23b369831e1 @u0 @x1 @x2 @u3 @u4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_arrow_e3190038bf704715834eb23b369831e1 @u0 @x1 @x2 @u3 @u4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e3190038bf704715834eb23b369831e1))
  :named kinding_Tm_arrow_e3190038bf704715834eb23b369831e1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-179,56); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_e3190038bf704715834eb23b369831e1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_e3190038bf704715834eb23b369831e1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid Pulse.Common_pre_typing_Tm_arrow_e3190038bf704715834eb23b369831e1))
  :named Pulse.Common_pre_typing_Tm_arrow_e3190038bf704715834eb23b369831e1))
; interpretation_Tm_arrow_e3190038bf704715834eb23b369831e1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(177,106-179,56); use=Pulse.Common.fst(187,4-187,104)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e3190038bf704715834eb23b369831e1 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
     (and
      ;; def=Pulse.Common.fst(177,106-179,56); use=Pulse.Common.fst(187,4-187,104)
      (forall ((@x10 Term))
       (! (implies
         (HasType @x10 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3))
         (HasType
          (ApplyTT @x0 @x10)
          (Tm_refine_5b7ef0805b437dbfca6e680395cc7525 @u4 @u1 @u5 @x6 @x2 @x3 @x10 @x7 @x8 @x9)))
        :pattern ((ApplyTT @x0 @x10))
        :qid Pulse.Common_interpretation_Tm_arrow_e3190038bf704715834eb23b369831e1.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_e3190038bf704715834eb23b369831e1 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)))
    :qid Pulse.Common_interpretation_Tm_arrow_e3190038bf704715834eb23b369831e1))
  :named Pulse.Common_interpretation_Tm_arrow_e3190038bf704715834eb23b369831e1))







(declare-fun
 Tm_abs_b4ffa64275bd064e12fae298ae38d774
 (Universe Term Term Universe Term Term Universe Term Term)
 Term)
; typing_Tm_abs_b4ffa64275bd064e12fae298ae38d774
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(187,53-187,74)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_abs_b4ffa64275bd064e12fae298ae38d774 @u0 @x1 @x2 @u3 @x4 @x5 @u6 @x7 @x8)
     (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2))
    :pattern ((Tm_abs_b4ffa64275bd064e12fae298ae38d774 @u0 @x1 @x2 @u3 @x4 @x5 @u6 @x7 @x8))
    :qid typing_Tm_abs_b4ffa64275bd064e12fae298ae38d774))
  :named typing_Tm_abs_b4ffa64275bd064e12fae298ae38d774))
; interpretation_Tm_abs_b4ffa64275bd064e12fae298ae38d774
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(187,53-187,74)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT (Tm_abs_b4ffa64275bd064e12fae298ae38d774 @u1 @x2 @x3 @u4 @x5 @x6 @u7 @x8 @x9) @x0)
     (Prims.eq2
      @u4
      @x5
      (ApplyTT @x6 (FStar.List.Tot.Base.index @u1 @x2 @x3 @x0))
      (FStar.List.Tot.Base.index
       @u4
       @x5
       (Pulse.Common.map_dec @u7 @u1 @u4 @x8 @x2 @x5 @x9 @x3 @x6)
       @x0)))
    :pattern
     ((ApplyTT (Tm_abs_b4ffa64275bd064e12fae298ae38d774 @u1 @x2 @x3 @u4 @x5 @x6 @u7 @x8 @x9) @x0))
    :qid interpretation_Tm_abs_b4ffa64275bd064e12fae298ae38d774))
  :named interpretation_Tm_abs_b4ffa64275bd064e12fae298ae38d774))



(declare-fun Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75 (Universe Term Term) Term)
; typing_Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(187,53-187,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75 @u0 @x1 @x2)
     (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b @u0 @x1 @x2))
    :pattern ((Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75 @u0 @x1 @x2))
    :qid typing_Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75))
  :named typing_Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75))
; interpretation_Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Common.fst(178,20-178,42); use=Pulse.Common.fst(187,53-187,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75 @u1 @x2 @x3) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75))
  :named interpretation_Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75))





; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   ('z: Type)
;   (top: 'z)
;   (f: (x: 'a{x << top} -> 'b))
;   (xs: Prims.list 'a {xs << top}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (forall (i: Prims.nat).
;           i < FStar.List.Tot.Base.length xs ==> (forall (x: 'a). x << xs ==> x << top)) /\
;       (forall (any_result: Type0).
;           i:
;           Prims.nat
;             { i < FStar.List.Tot.Base.length xs /\
;               i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) } ==
;           any_result ==>
;           (forall (i: Prims.nat).
;               i < FStar.List.Tot.Base.length xs ==> (forall (x: 'a). x << xs ==> x << top)) /\
;           (forall (i:
;               Prims.nat
;                 { i < FStar.List.Tot.Base.length xs /\
;                   i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) }).
;               (i < FStar.List.Tot.Base.length xs /\
;                 i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) ==>
;                 i < FStar.List.Tot.Base.length xs) /\
;               (forall (any_result:
;                   i:
;                   Prims.nat
;                     { i < FStar.List.Tot.Base.length xs /\
;                       i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) }).
;                   i == any_result ==>
;                   (forall (any_result: 'a).
;                       FStar.List.Tot.Base.index xs i == any_result ==>
;                       FStar.List.Tot.Base.index xs i << top /\
;                       (forall (return_val: x: 'a{x << top}).
;                           return_val == FStar.List.Tot.Base.index xs i ==>
;                           FStar.List.Tot.Base.index xs i == return_val ==>
;                           (forall (any_result: 'b).
;                               f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                               (forall (x: 'a). x << xs ==> x << top) /\
;                               (forall (any_result: (x: 'a{x << top} -> 'b)).
;                                   f == any_result ==>
;                                   (forall (any_result: Prims.list 'b).
;                                       Pulse.Common.map_dec top xs f == any_result ==>
;                                       i < FStar.List.Tot.Base.length xs /\
;                                       i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) ==>
;                                       i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f)
;                                   ))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (forall (i:
;               Prims.nat
;                 { i < FStar.List.Tot.Base.length xs /\
;                   i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) }).
;               f (FStar.List.Tot.Base.index xs i) ==
;               FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) i) ==>
;           p pure_result) ==>
;       (forall (x: i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;           (* - Could not prove post-condition *)
;           (forall (x: 'a). x << xs ==> x << top) /\
;           (forall (any_result: (x: 'a{x << top} -> 'b)).
;               f == any_result ==>
;               (forall (any_result: Prims.list 'b).
;                   Pulse.Common.map_dec top xs f == any_result ==>
;                   (forall (x: 'a). x << xs ==> x << top))) /\
;           (FStar.List.Tot.Base.index xs x << top) /\
;           (forall (return_val: x: 'a{x << top}).
;               return_val == FStar.List.Tot.Base.index xs x ==>
;               (forall (any_result: 'b).
;                   f (FStar.List.Tot.Base.index xs x) == any_result ==>
;                   (forall (x: 'a). x << xs ==> x << top) /\
;                   (forall (any_result: (x: 'a{x << top} -> 'b)).
;                       f == any_result ==>
;                       (forall (any_result: Prims.list 'b).
;                           Pulse.Common.map_dec top xs f == any_result ==>
;                           x < FStar.List.Tot.Base.length xs ==>
;                           x < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f)))))) /\
;       (forall (any_result: (_: i: Prims.nat{i < FStar.List.Tot.Base.length xs} -> Prims.prop)).
;           (fun x ->
;               f (FStar.List.Tot.Base.index xs x) ==
;               FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) x) ==
;           any_result ==>
;           (forall (i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;               (* - Could not prove post-condition *)
;               (forall (x: 'a). x << xs ==> x << top) /\
;               (forall (any_result: (x: 'a{x << top} -> 'b)).
;                   f == any_result ==>
;                   (forall (any_result: Prims.list 'b).
;                       Pulse.Common.map_dec top xs f == any_result ==>
;                       (forall (x: 'a). x << xs ==> x << top)))) /\
;           (forall (any_result: (_: i: Prims.nat{i < FStar.List.Tot.Base.length xs} -> Prims.prop)).
;               (fun _ -> Prims.l_True) == any_result ==>
;               (forall (i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;                   (* - Could not prove post-condition *)
;                   FStar.List.Tot.Base.index xs i << top /\
;                   (forall (return_val: x: 'a{x << top}).
;                       return_val == FStar.List.Tot.Base.index xs i ==>
;                       (forall (any_result: 'b).
;                           f (FStar.List.Tot.Base.index xs i) == any_result ==>
;                           (forall (x: 'a). x << xs ==> x << top) /\
;                           (forall (any_result: (x: 'a{x << top} -> 'b)).
;                               f == any_result ==>
;                               (forall (any_result: Prims.list 'b).
;                                   Pulse.Common.map_dec top xs f == any_result ==>
;                                   i < FStar.List.Tot.Base.length xs ==>
;                                   i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f)))))
;               ) /\
;               (forall (any_result:
;                   (_: i: Prims.nat{i < FStar.List.Tot.Base.length xs} -> Prims.prop)).
;                   (fun i ->
;                       f (FStar.List.Tot.Base.index xs i) ==
;                       FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) i) ==
;                   any_result ==>
;                   (forall (x: 'a). x << xs ==> x << top) /\
;                   (forall (any_result: (x: 'a{x << top} -> 'b)).
;                       f == any_result ==>
;                       (forall (any_result: Prims.list 'b).
;                           Pulse.Common.map_dec top xs f == any_result ==>
;                           (forall (any_result:
;                               (i: Prims.nat{i < FStar.List.Tot.Base.length xs}
;                                   -> FStar.Pervasives.Lemma
;                                     (ensures
;                                       f (FStar.List.Tot.Base.index xs i) ==
;                                       FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) i)))
;                               (any_result:
;                               (x: i: Prims.nat{i < FStar.List.Tot.Base.length xs}
;                                   -> FStar.Pervasives.Lemma
;                                     (ensures
;                                       f (FStar.List.Tot.Base.index xs x) ==
;                                       FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) x)))
;                               (pure_result: Prims.unit).
;                               (forall (x: i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;                                   f (FStar.List.Tot.Base.index xs x) ==
;                                   FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) x) ==>
;                               p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_map_dec_index’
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
       (HasType @x0 (Tm_type uu___332))
       (HasType @x1 (Tm_type uu___333))
       (HasType @x2 (Tm_type uu___334))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 uu___332 uu___334 @x0 @x2 @x3 @x1 uu___333))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___332 uu___334 @x0 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Common.fst(187,4-187,104); use=Pulse.Common.fst(187,4-187,104)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
          (and
           ;; def=Pulse.Common.fst(186,19-186,79); use=Pulse.Common.fst(187,4-187,104)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.nat)
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
               (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___332 @x0 @x5))))
              ;; def=Pulse.Common.fst(186,66-186,67); use=Pulse.Common.fst(187,4-187,104)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 @x0)
                  ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,4-187,104)
                  (Valid
                   ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,4-187,104)
                   (Prims.precedes
                    uu___332
                    uu___332
                    @x0
                    (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___332 uu___334 @x0 @x2 @x3)
                    @x8
                    @x5)))
                 ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(186,66-186,67)
                 (or
                  label_1
                  ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                  (Valid
                   ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                   (Prims.precedes uu___332 uu___334 @x0 @x2 @x8 @x3))))
                :qid @query.3)))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_type U_zero))
               ;; def=Prims.fst(264,22-264,23); use=Pulse.Common.fst(187,4-187,104)
               (=
                (Tm_refine_ee5398e6849c79f849a48138a3541e38
                 uu___332
                 uu___333
                 uu___334
                 @x0
                 @x5
                 @x1
                 @x2
                 @x3
                 @x4)
                @x7))
              ;; def=Pulse.Common.fst(186,19-186,79); use=Pulse.Common.fst(187,4-187,104)
              (and
               ;; def=Pulse.Common.fst(186,19-186,79); use=Pulse.Common.fst(187,4-187,104)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Prims.nat)
                   ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                   (<
                    (BoxInt_proj_0 @x8)
                    (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___332 @x0 @x5))))
                  ;; def=Pulse.Common.fst(186,66-186,67); use=Pulse.Common.fst(187,4-187,104)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 @x0)
                      ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,4-187,104)
                      (Valid
                       ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,4-187,104)
                       (Prims.precedes
                        uu___332
                        uu___332
                        @x0
                        (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___332 uu___334 @x0 @x2 @x3)
                        @x9
                        @x5)))
                     ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(186,66-186,67)
                     (or
                      label_2
                      ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                      (Valid
                       ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                       (Prims.precedes uu___332 uu___334 @x0 @x2 @x9 @x3))))
                    :qid @query.6)))
                 :qid @query.5))
               ;; def=Pulse.Common.fst(186,19-186,79); use=Pulse.Common.fst(187,4-187,104)
               (forall ((@x8 Term))
                (! (implies
                  (HasType
                   @x8
                   (Tm_refine_ee5398e6849c79f849a48138a3541e38
                    uu___332
                    uu___333
                    uu___334
                    @x0
                    @x5
                    @x1
                    @x2
                    @x3
                    @x4))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
                  (and
                   (implies
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                    (and
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                     (<
                      (BoxInt_proj_0 @x8)
                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___332 @x0 @x5)))
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                     (<
                      (BoxInt_proj_0 @x8)
                      (BoxInt_proj_0
                       (FStar.List.Tot.Base.length
                        uu___333
                        @x1
                        (Pulse.Common.map_dec uu___334 uu___332 uu___333 @x2 @x0 @x1 @x3 @x5 @x4)))))
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(186,45-186,46)
                    (or
                     label_3
                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                     (<
                      (BoxInt_proj_0 @x8)
                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___332 @x0 @x5)))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType
                        @x9
                        (Tm_refine_ee5398e6849c79f849a48138a3541e38
                         uu___332
                         uu___333
                         uu___334
                         @x0
                         @x5
                         @x1
                         @x2
                         @x3
                         @x4))
                       ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=Pulse.Common.fst(187,4-187,104)
                       (= @x8 @x9))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 @x0)
                          ;; def=Pulse.Common.fst(185,38-186,47); use=Pulse.Common.fst(187,4-187,104)
                          (= (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x8) @x10))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
                         (and
                          ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(186,31-186,47)
                          (or
                           label_4
                           ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                           (Valid
                            ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                            (Prims.precedes
                             uu___332
                             uu___334
                             @x0
                             @x2
                             (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x8)
                             @x3)))
                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(187,4-187,104)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType
                               @x11
                               (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703
                                uu___332
                                uu___334
                                @x0
                                @x2
                                @x3))
                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(187,4-187,104)
                              (= @x11 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x8))
                              ;; def=Pulse.Common.fst(185,39-186,47); use=Pulse.Common.fst(187,4-187,104)
                              (= (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x8) @x11))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 @x1)
                                 ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(187,4-187,104)
                                 (=
                                  (ApplyTT @x4 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x8))
                                  @x12))
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
                                (and
                                 ;; def=Pulse.Common.fst(186,66-186,67); use=Pulse.Common.fst(187,4-187,104)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 @x0)
                                     ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,4-187,104)
                                     (Valid
                                      ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,4-187,104)
                                      (Prims.precedes
                                       uu___332
                                       uu___332
                                       @x0
                                       (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
                                        uu___332
                                        uu___334
                                        @x0
                                        @x2
                                        @x3)
                                       @x13
                                       @x5)))
                                    ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(186,66-186,67)
                                    (or
                                     label_5
                                     ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                                     (Valid
                                      ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,4-187,104)
                                      (Prims.precedes uu___332 uu___334 @x0 @x2 @x13 @x3))))
                                   :qid @query.12))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x13
                                      (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                                       uu___332
                                       uu___334
                                       @x0
                                       @x2
                                       @x3
                                       @x1
                                       uu___333))
                                     ;; def=Pulse.Common.fst(44,50-185,35); use=Pulse.Common.fst(187,4-187,104)
                                     (= @x4 @x13))
                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 (Prims.list uu___333 @x1))
                                        ;; def=FStar.List.Tot.Base.fst(89,22-89,23); use=Pulse.Common.fst(187,4-187,104)
                                        (=
                                         (Pulse.Common.map_dec
                                          uu___334
                                          uu___332
                                          uu___333
                                          @x2
                                          @x0
                                          @x1
                                          @x3
                                          @x5
                                          @x4)
                                         @x14)
                                        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                                        (<
                                         (BoxInt_proj_0 @x8)
                                         (BoxInt_proj_0
                                          (FStar.List.Tot.Base.length uu___332 @x0 @x5)))
                                        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                                        (<
                                         (BoxInt_proj_0 @x8)
                                         (BoxInt_proj_0
                                          (FStar.List.Tot.Base.length
                                           uu___333
                                           @x1
                                           (Pulse.Common.map_dec
                                            uu___334
                                            uu___332
                                            uu___333
                                            @x2
                                            @x0
                                            @x1
                                            @x3
                                            @x5
                                            @x4)))))
                                       ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(186,78-186,79)
                                       (or
                                        label_6
                                        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,4-187,104)
                                        (<
                                         (BoxInt_proj_0 @x8)
                                         (BoxInt_proj_0
                                          (FStar.List.Tot.Base.length
                                           uu___333
                                           @x1
                                           (Pulse.Common.map_dec
                                            uu___334
                                            uu___332
                                            uu___333
                                            @x2
                                            @x0
                                            @x1
                                            @x3
                                            @x5
                                            @x4))))))
                                      :qid @query.14)))
                                   :qid @query.13))))
                               :qid @query.11)))
                            :qid @query.10))))
                        :qid @query.9)))
                     :qid @query.8))))
                 :qid @query.7))))
             :qid @query.4))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(187,4-187,104)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_7 (HasType @x7 Prims.unit))
               ;; def=Pulse.Common.fst(186,19-186,79); use=Pulse.Common.fst(187,4-187,104)
               (forall ((@x8 Term))
                (! (implies
                  (HasType
                   @x8
                   (Tm_refine_ee5398e6849c79f849a48138a3541e38
                    uu___332
                    uu___333
                    uu___334
                    @x0
                    @x5
                    @x1
                    @x2
                    @x3
                    @x4))
                  ;; def=Pulse.Common.fst(186,29-186,79); use=Pulse.Common.fst(187,4-187,104)
                  (or
                   label_8
                   ;; def=Pulse.Common.fst(186,29-186,79); use=Pulse.Common.fst(187,4-187,104)
                   (=
                    (ApplyTT @x4 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x8))
                    (FStar.List.Tot.Base.index
                     uu___333
                     @x1
                     (Pulse.Common.map_dec uu___334 uu___332 uu___333 @x2 @x0 @x1 @x3 @x5 @x4)
                     @x8))))
                 :qid @query.17)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(187,4-187,104)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(187,4-187,104)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(187,4-187,104)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(187,4-187,104)
                (ApplyTT @x6 @x7)))
             :qid @query.16)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
          (and
           ;; def=Pulse.Common.fst(187,4-187,104); use=Pulse.Common.fst(187,4-187,104)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___332 @x0 @x5))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,38-187,51)
              (and
               ;; def=Pulse.Common.fst(187,100-187,101); use=Pulse.Common.fst(187,38-187,51)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 @x0)
                   ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,38-187,51)
                   (Valid
                    ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,38-187,51)
                    (Prims.precedes
                     uu___332
                     uu___332
                     @x0
                     (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___332 uu___334 @x0 @x2 @x3)
                     @x8
                     @x5)))
                  ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                  (or
                   label_9
                   ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                   (Valid
                    ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                    (Prims.precedes uu___332 uu___334 @x0 @x2 @x8 @x3))))
                 :qid @query.19))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,38-187,51)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType
                    @x8
                    (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                     uu___332
                     uu___334
                     @x0
                     @x2
                     @x3
                     @x1
                     uu___333))
                   ;; def=Pulse.Common.fst(44,50-185,35); use=Pulse.Common.fst(187,38-187,51)
                   (= @x4 @x8))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,38-187,51)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (Prims.list uu___333 @x1))
                      ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(187,38-187,51)
                      (=
                       (Pulse.Common.map_dec uu___334 uu___332 uu___333 @x2 @x0 @x1 @x3 @x5 @x4)
                       @x9))
                     ;; def=Pulse.Common.fst(187,79-187,80); use=Pulse.Common.fst(187,38-187,51)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 @x0)
                         ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,38-187,51)
                         (Valid
                          ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,38-187,51)
                          (Prims.precedes
                           uu___332
                           uu___332
                           @x0
                           (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___332 uu___334 @x0 @x2 @x3)
                           @x10
                           @x5)))
                        ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,79-187,80)
                        (or
                         label_10
                         ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                         (Valid
                          ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                          (Prims.precedes uu___332 uu___334 @x0 @x2 @x10 @x3))))
                       :qid @query.22)))
                    :qid @query.21)))
                 :qid @query.20))
               ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
               (or
                label_11
                ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                (Valid
                 ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                 (Prims.precedes
                  uu___332
                  uu___334
                  @x0
                  @x2
                  (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x7)
                  @x3)))
               ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(187,38-187,51)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType
                    @x8
                    (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 uu___332 uu___334 @x0 @x2 @x3))
                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(187,38-187,51)
                   (= @x8 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x7)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,38-187,51)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 @x1)
                      ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(187,38-187,51)
                      (= (ApplyTT @x4 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x7)) @x9))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,38-187,51)
                     (and
                      ;; def=Pulse.Common.fst(187,100-187,101); use=Pulse.Common.fst(187,38-187,51)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 @x0)
                          ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,38-187,51)
                          (Valid
                           ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,38-187,51)
                           (Prims.precedes
                            uu___332
                            uu___332
                            @x0
                            (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
                             uu___332
                             uu___334
                             @x0
                             @x2
                             @x3)
                            @x10
                            @x5)))
                         ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                         (or
                          label_12
                          ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                          (Valid
                           ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,38-187,51)
                           (Prims.precedes uu___332 uu___334 @x0 @x2 @x10 @x3))))
                        :qid @query.25))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,38-187,51)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType
                           @x10
                           (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                            uu___332
                            uu___334
                            @x0
                            @x2
                            @x3
                            @x1
                            uu___333))
                          ;; def=Pulse.Common.fst(44,50-185,35); use=Pulse.Common.fst(187,38-187,51)
                          (= @x4 @x10))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,38-187,51)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 (Prims.list uu___333 @x1))
                             ;; def=FStar.List.Tot.Base.fst(89,22-89,23); use=Pulse.Common.fst(187,38-187,51)
                             (=
                              (Pulse.Common.map_dec
                               uu___334
                               uu___332
                               uu___333
                               @x2
                               @x0
                               @x1
                               @x3
                               @x5
                               @x4)
                              @x11)
                             ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(187,38-187,51)
                             (<
                              (BoxInt_proj_0 @x7)
                              (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___332 @x0 @x5))))
                            ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.Classical.fsti(52,23-52,24)
                            (or
                             label_13
                             ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,38-187,51)
                             (<
                              (BoxInt_proj_0 @x7)
                              (BoxInt_proj_0
                               (FStar.List.Tot.Base.length
                                uu___333
                                @x1
                                (Pulse.Common.map_dec
                                 uu___334
                                 uu___332
                                 uu___333
                                 @x2
                                 @x0
                                 @x1
                                 @x3
                                 @x5
                                 @x4))))))
                           :qid @query.27)))
                        :qid @query.26))))
                    :qid @query.24)))
                 :qid @query.23))))
             :qid @query.18))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b uu___332 @x0 @x5))
               ;; def=FStar.Classical.fsti(52,12-196,31); use=Pulse.Common.fst(187,4-187,104)
               (=
                (Tm_abs_b4ffa64275bd064e12fae298ae38d774
                 uu___332
                 @x0
                 @x5
                 uu___333
                 @x1
                 @x4
                 uu___334
                 @x2
                 @x3)
                @x7))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
              (and
               ;; def=Pulse.Common.fst(187,4-187,104); use=Pulse.Common.fst(187,4-187,104)
               (forall ((@x8 Term))
                (! (implies
                  (HasType @x8 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___332 @x0 @x5))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,53-187,74)
                  (and
                   ;; def=Pulse.Common.fst(187,100-187,101); use=Pulse.Common.fst(187,53-187,74)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 @x0)
                       ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,53-187,74)
                       (Valid
                        ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,53-187,74)
                        (Prims.precedes
                         uu___332
                         uu___332
                         @x0
                         (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___332 uu___334 @x0 @x2 @x3)
                         @x9
                         @x5)))
                      ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                      (or
                       label_14
                       ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                       (Valid
                        ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                        (Prims.precedes uu___332 uu___334 @x0 @x2 @x9 @x3))))
                     :qid @query.30))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,53-187,74)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType
                        @x9
                        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                         uu___332
                         uu___334
                         @x0
                         @x2
                         @x3
                         @x1
                         uu___333))
                       ;; def=Pulse.Common.fst(44,50-185,35); use=Pulse.Common.fst(187,53-187,74)
                       (= @x4 @x9))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,53-187,74)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 (Prims.list uu___333 @x1))
                          ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(187,53-187,74)
                          (=
                           (Pulse.Common.map_dec uu___334 uu___332 uu___333 @x2 @x0 @x1 @x3 @x5 @x4)
                           @x10))
                         ;; def=Pulse.Common.fst(187,79-187,80); use=Pulse.Common.fst(187,53-187,74)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 @x0)
                             ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,53-187,74)
                             (Valid
                              ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,53-187,74)
                              (Prims.precedes
                               uu___332
                               uu___332
                               @x0
                               (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
                                uu___332
                                uu___334
                                @x0
                                @x2
                                @x3)
                               @x11
                               @x5)))
                            ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,79-187,80)
                            (or
                             label_15
                             ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                             (Valid
                              ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                              (Prims.precedes uu___332 uu___334 @x0 @x2 @x11 @x3))))
                           :qid @query.33)))
                        :qid @query.32)))
                     :qid @query.31))))
                 :qid @query.29))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b uu___332 @x0 @x5))
                   ;; def=FStar.Classical.fsti(49,8-49,9); use=Pulse.Common.fst(187,4-187,104)
                   (= (Tm_abs_e8d6abb3c868f1279a748b5d87ecdb75 uu___332 @x0 @x5) @x8))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
                  (and
                   ;; def=Pulse.Common.fst(187,4-187,104); use=Pulse.Common.fst(187,4-187,104)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___332 @x0 @x5))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,53-187,74)
                      (and
                       ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                       (or
                        label_16
                        ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                        (Valid
                         ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                         (Prims.precedes
                          uu___332
                          uu___334
                          @x0
                          @x2
                          (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x9)
                          @x3)))
                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(187,53-187,74)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703
                             uu___332
                             uu___334
                             @x0
                             @x2
                             @x3))
                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(187,53-187,74)
                           (= @x10 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x9)))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,53-187,74)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 @x1)
                              ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(187,53-187,74)
                              (= (ApplyTT @x4 (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x9)) @x11))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,53-187,74)
                             (and
                              ;; def=Pulse.Common.fst(187,100-187,101); use=Pulse.Common.fst(187,53-187,74)
                              (forall ((@x12 Term))
                               (! (implies
                                 (and
                                  (HasType @x12 @x0)
                                  ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,53-187,74)
                                  (Valid
                                   ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,53-187,74)
                                   (Prims.precedes
                                    uu___332
                                    uu___332
                                    @x0
                                    (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
                                     uu___332
                                     uu___334
                                     @x0
                                     @x2
                                     @x3)
                                    @x12
                                    @x5)))
                                 ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                                 (or
                                  label_17
                                  ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                                  (Valid
                                   ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,53-187,74)
                                   (Prims.precedes uu___332 uu___334 @x0 @x2 @x12 @x3))))
                                :qid @query.38))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,53-187,74)
                              (forall ((@x12 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x12
                                   (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                                    uu___332
                                    uu___334
                                    @x0
                                    @x2
                                    @x3
                                    @x1
                                    uu___333))
                                  ;; def=Pulse.Common.fst(44,50-185,35); use=Pulse.Common.fst(187,53-187,74)
                                  (= @x4 @x12))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,53-187,74)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 (Prims.list uu___333 @x1))
                                     ;; def=FStar.List.Tot.Base.fst(89,22-89,23); use=Pulse.Common.fst(187,53-187,74)
                                     (=
                                      (Pulse.Common.map_dec
                                       uu___334
                                       uu___332
                                       uu___333
                                       @x2
                                       @x0
                                       @x1
                                       @x3
                                       @x5
                                       @x4)
                                      @x13)
                                     ;; def=Pulse.Common.fst(177,113-177,128); use=Pulse.Common.fst(187,53-187,74)
                                     (<
                                      (BoxInt_proj_0 @x9)
                                      (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___332 @x0 @x5))))
                                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(179,54-179,55)
                                    (or
                                     label_18
                                     ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(187,53-187,74)
                                     (<
                                      (BoxInt_proj_0 @x9)
                                      (BoxInt_proj_0
                                       (FStar.List.Tot.Base.length
                                        uu___333
                                        @x1
                                        (Pulse.Common.map_dec
                                         uu___334
                                         uu___332
                                         uu___333
                                         @x2
                                         @x0
                                         @x1
                                         @x3
                                         @x5
                                         @x4))))))
                                   :qid @query.40)))
                                :qid @query.39))))
                            :qid @query.37)))
                         :qid @query.36))))
                     :qid @query.35))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (Tm_arrow_238bc3348ce8b1767ae646c0e4efd24b uu___332 @x0 @x5))
                       ;; def=FStar.Classical.fsti(49,11-49,12); use=Pulse.Common.fst(187,4-187,104)
                       (=
                        (Tm_abs_b4ffa64275bd064e12fae298ae38d774
                         uu___332
                         @x0
                         @x5
                         uu___333
                         @x1
                         @x4
                         uu___334
                         @x2
                         @x3)
                        @x9))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(187,4-187,104)
                      (and
                       ;; def=Pulse.Common.fst(187,100-187,101); use=Pulse.Common.fst(187,100-187,101)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType @x10 @x0)
                           ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,100-187,101)
                           (Valid
                            ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(187,100-187,101)
                            (Prims.precedes
                             uu___332
                             uu___332
                             @x0
                             (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8
                              uu___332
                              uu___334
                              @x0
                              @x2
                              @x3)
                             @x10
                             @x5)))
                          ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                          (or
                           label_19
                           ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                           (Valid
                            ;; def=Pulse.Common.fst(185,44-185,50); use=Pulse.Common.fst(187,100-187,101)
                            (Prims.precedes uu___332 uu___334 @x0 @x2 @x10 @x3))))
                         :qid @query.42))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                             uu___332
                             uu___334
                             @x0
                             @x2
                             @x3
                             @x1
                             uu___333))
                           ;; def=Pulse.Common.fst(44,50-185,35); use=Pulse.Common.fst(187,4-187,104)
                           (= @x4 @x10))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 (Prims.list uu___333 @x1))
                              ;; def=Pulse.Common.fst(177,92-187,102); use=Pulse.Common.fst(187,4-187,104)
                              (=
                               (Pulse.Common.map_dec
                                uu___334
                                uu___332
                                uu___333
                                @x2
                                @x0
                                @x1
                                @x3
                                @x5
                                @x4)
                               @x11))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                             (forall ((@x12 Term))
                              (! (implies
                                (HasType
                                 @x12
                                 (Tm_arrow_e3190038bf704715834eb23b369831e1
                                  uu___332
                                  @x0
                                  @x5
                                  uu___333
                                  uu___334
                                  @x4
                                  @x1
                                  @x2
                                  @x3))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(187,4-187,104)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (HasType
                                    @x13
                                    (Tm_arrow_e3190038bf704715834eb23b369831e1
                                     uu___332
                                     @x0
                                     @x5
                                     uu___333
                                     uu___334
                                     @x4
                                     @x1
                                     @x2
                                     @x3))
                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(187,14-187,26)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType @x14 Prims.unit)
                                       ;; def=FStar.Classical.fsti(197,12-197,32); use=Pulse.Common.fst(187,14-187,26)
                                       (forall ((@x15 Term))
                                        (! (implies
                                          (HasType
                                           @x15
                                           (Tm_refine_f3a1334d3b10190c1395939660b6a4d8
                                            uu___332
                                            @x0
                                            @x5))
                                          ;; def=Pulse.Common.fst(179,19-179,55); use=Pulse.Common.fst(187,14-187,26)
                                          (=
                                           (ApplyTT
                                            @x4
                                            (FStar.List.Tot.Base.index uu___332 @x0 @x5 @x15))
                                           (FStar.List.Tot.Base.index
                                            uu___333
                                            @x1
                                            (Pulse.Common.map_dec
                                             uu___334
                                             uu___332
                                             uu___333
                                             @x2
                                             @x0
                                             @x1
                                             @x3
                                             @x5
                                             @x4)
                                            @x15)))
                                         :qid @query.48)))
                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(187,14-187,26)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(187,14-187,26)
                                       (ApplyTT @x6 @x14)))
                                     :qid @query.47)))
                                  :qid @query.46)))
                               :qid @query.45)))
                            :qid @query.44)))
                         :qid @query.43))))
                     :qid @query.41))))
                 :qid @query.34))))
             :qid @query.28))))
         :qid @query.15))))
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

; QUERY ID: (Pulse.Common.lemma_map_dec_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___273 () Universe)
; universe local constant
(declare-fun uu___274 () Universe)
; universe local constant
(declare-fun uu___275 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









(declare-fun
 Tm_refine_ee5398e6849c79f849a48138a3541e38
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(191,4-191,23)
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
   (! (HasType
     (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ee5398e6849c79f849a48138a3541e38))
  :named refinement_kinding_Tm_refine_ee5398e6849c79f849a48138a3541e38))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(191,4-191,23)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(191,4-191,23)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x5 @x6)))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(191,4-191,23)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u3
         @x7
         (Pulse.Common.map_dec @u4 @u2 @u3 @x8 @x5 @x7 @x9 @x6 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_ee5398e6849c79f849a48138a3541e38))
  :named refinement_interpretation_Tm_refine_ee5398e6849c79f849a48138a3541e38))
; haseq for Tm_refine_ee5398e6849c79f849a48138a3541e38
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,52); use=Pulse.Common.fst(191,4-191,23)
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
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ee5398e6849c79f849a48138a3541e38 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_ee5398e6849c79f849a48138a3541e38))
  :named haseqTm_refine_ee5398e6849c79f849a48138a3541e38))
; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   ('z: Type)
;   (top: 'z)
;   (f: (x: 'a{x << top} -> 'b))
;   (xs: Prims.list 'a {xs << top})
;   (i: Prims.nat{i < FStar.List.Tot.Base.length xs}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.List.Tot.Base.index xs i << top /\
;       (forall (return_val: x: 'a{x << top}).
;           return_val == FStar.List.Tot.Base.index xs i ==>
;           (forall (any_result: 'b).
;               f (FStar.List.Tot.Base.index xs i) == any_result ==>
;               (forall (x: 'a). x << xs ==> x << top) /\
;               (forall (any_result: (x: 'a{x << top} -> 'b)).
;                   f == any_result ==>
;                   (forall (any_result: Prims.list 'b).
;                       Pulse.Common.map_dec top xs f == any_result ==>
;                       i < FStar.List.Tot.Base.length xs ==>
;                       i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f)))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           f (FStar.List.Tot.Base.index xs i) ==
;           FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) i ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (forall (i:
;               Prims.nat
;                 { i < FStar.List.Tot.Base.length xs /\
;                   i < FStar.List.Tot.Base.length (Pulse.Common.map_dec top xs f) }).
;               f (FStar.List.Tot.Base.index xs i) ==
;               FStar.List.Tot.Base.index (Pulse.Common.map_dec top xs f) i) ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_map_dec_index_i’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___273))
       (HasType @x1 (Tm_type uu___274))
       (HasType @x2 (Tm_type uu___275))
       (HasType @x3 @x2)
       (HasType
        @x4
        (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8 uu___273 uu___275 @x0 @x2 @x3 @x1 uu___274))
       (HasType @x5 (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___273 uu___275 @x0 @x2 @x3))
       (HasType @x6 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 uu___273 @x0 @x5)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Common.fst(191,4-191,32); use=Pulse.Common.fst(191,4-191,32)
       (forall ((@x7 Term))
        (! (implies
          (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(191,4-191,32)
          (and
           ;; def=Pulse.Common.fst(189,46-189,52); use=Pulse.Common.fst(190,21-190,37)
           (or
            label_1
            ;; def=Pulse.Common.fst(189,46-189,52); use=Pulse.Common.fst(191,4-191,32)
            (Valid
             ;; def=Pulse.Common.fst(189,46-189,52); use=Pulse.Common.fst(191,4-191,32)
             (Prims.precedes
              uu___273
              uu___275
              @x0
              @x2
              (FStar.List.Tot.Base.index uu___273 @x0 @x5 @x6)
              @x3)))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Common.fst(191,4-191,32)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType
                @x8
                (Tm_refine_d78b3c5dbd6f982f5f45479dd8c01703 uu___273 uu___275 @x0 @x2 @x3))
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Common.fst(191,4-191,32)
               (= @x8 (FStar.List.Tot.Base.index uu___273 @x0 @x5 @x6)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(191,4-191,32)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 @x1)
                  ;; def=Prims.fst(160,41-160,42); use=Pulse.Common.fst(191,4-191,32)
                  (= (ApplyTT @x4 (FStar.List.Tot.Base.index uu___273 @x0 @x5 @x6)) @x9))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Common.fst(191,4-191,32)
                 (and
                  ;; def=Pulse.Common.fst(190,56-190,57); use=Pulse.Common.fst(191,4-191,32)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 @x0)
                      ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(191,4-191,32)
                      (Valid
                       ;; def=Pulse.Common.fst(44,60-44,66); use=Pulse.Common.fst(191,4-191,32)
                       (Prims.precedes
                        uu___273
                        uu___273
                        @x0
                        (Tm_refine_3a2e61741a4439424919f4ad5c7e64d8 uu___273 uu___275 @x0 @x2 @x3)
                        @x10
                        @x5)))
                     ;; def=Pulse.Common.fst(189,46-189,52); use=Pulse.Common.fst(190,56-190,57)
                     (or
                      label_2
                      ;; def=Pulse.Common.fst(189,46-189,52); use=Pulse.Common.fst(191,4-191,32)
                      (Valid
                       ;; def=Pulse.Common.fst(189,46-189,52); use=Pulse.Common.fst(191,4-191,32)
                       (Prims.precedes uu___273 uu___275 @x0 @x2 @x10 @x3))))
                    :qid @query.4))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(191,4-191,32)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType
                       @x10
                       (Tm_arrow_7d7be23b56970d5e7d4113ee93ccbff8
                        uu___273
                        uu___275
                        @x0
                        @x2
                        @x3
                        @x1
                        uu___274))
                      ;; def=Pulse.Common.fst(44,50-189,37); use=Pulse.Common.fst(191,4-191,32)
                      (= @x4 @x10))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Common.fst(191,4-191,32)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 (Prims.list uu___274 @x1))
                         ;; def=FStar.List.Tot.Base.fst(89,22-89,23); use=Pulse.Common.fst(191,4-191,32)
                         (=
                          (Pulse.Common.map_dec uu___275 uu___273 uu___274 @x2 @x0 @x1 @x3 @x5 @x4)
                          @x11)
                         ;; def=Pulse.Common.fst(189,98-189,113); use=Pulse.Common.fst(191,4-191,32)
                         (<
                          (BoxInt_proj_0 @x6)
                          (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___273 @x0 @x5))))
                        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(190,68-190,69)
                        (or
                         label_3
                         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Common.fst(191,4-191,32)
                         (<
                          (BoxInt_proj_0 @x6)
                          (BoxInt_proj_0
                           (FStar.List.Tot.Base.length
                            uu___274
                            @x1
                            (Pulse.Common.map_dec uu___275 uu___273 uu___274 @x2 @x0 @x1 @x3 @x5 @x4))))))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(191,4-191,32)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_4 (HasType @x8 Prims.unit))
               ;; def=Pulse.Common.fst(190,19-190,69); use=Pulse.Common.fst(191,4-191,32)
               (or
                label_5
                ;; def=Pulse.Common.fst(190,19-190,69); use=Pulse.Common.fst(191,4-191,32)
                (=
                 (ApplyTT @x4 (FStar.List.Tot.Base.index uu___273 @x0 @x5 @x6))
                 (FStar.List.Tot.Base.index
                  uu___274
                  @x1
                  (Pulse.Common.map_dec uu___275 uu___273 uu___274 @x2 @x0 @x1 @x3 @x5 @x4)
                  @x6))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(191,4-191,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(191,4-191,32)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(191,4-191,32)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(191,4-191,32)
                (ApplyTT @x7 @x8)))
             :qid @query.8)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Common.fst(191,4-191,32)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.unit)
              ;; def=Pulse.Common.fst(186,19-186,79); use=Pulse.Common.fst(191,4-191,23)
              (forall ((@x9 Term))
               (! (implies
                 (HasType
                  @x9
                  (Tm_refine_ee5398e6849c79f849a48138a3541e38
                   uu___273
                   uu___274
                   uu___275
                   @x0
                   @x5
                   @x1
                   @x2
                   @x3
                   @x4))
                 ;; def=Pulse.Common.fst(186,29-186,79); use=Pulse.Common.fst(191,4-191,23)
                 (=
                  (ApplyTT @x4 (FStar.List.Tot.Base.index uu___273 @x0 @x5 @x9))
                  (FStar.List.Tot.Base.index
                   uu___274
                   @x1
                   (Pulse.Common.map_dec uu___275 uu___273 uu___274 @x2 @x0 @x1 @x3 @x5 @x4)
                   @x9)))
                :qid @query.10)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(191,4-191,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Common.fst(191,4-191,32)
              (ApplyTT @x7 @x8)))
            :qid @query.9)))
         :qid @query.7))))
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

; QUERY ID: (Pulse.Common.lemma_map_dec_index_i, 1)
; STATUS: unsat
