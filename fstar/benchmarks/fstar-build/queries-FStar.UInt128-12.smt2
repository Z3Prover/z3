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

(declare-fun FStar.Pervasives.ambient (Universe Term Term) Term)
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
; Constructor
(declare-fun FStar.UInt128.Mkuint128 (Term Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@high (Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@low (Term) Term)
(declare-fun FStar.UInt128.n (Dummy_sort) Term)
(declare-fun FStar.UInt128.t (Dummy_sort) Term)
; Constructor
(declare-fun FStar.UInt128.uint128 () Term)
(declare-fun FStar.UInt128.uu___0 () Term)
(declare-fun FStar.UInt128.uu___1 () Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Discriminator definition
(define-fun is-FStar.UInt128.Mkuint128 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 239)
  (=
   __@x0
   (FStar.UInt128.Mkuint128
    (FStar.UInt128.Mkuint128_@low __@x0)
    (FStar.UInt128.Mkuint128_@high __@x0)))))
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
; Assumption: FStar.UInt128.uint128__uu___haseq
;;; Fact-ids: Name FStar.UInt128.uint128__uu___haseq; Namespace FStar.UInt128
(assert
 (! (Valid (Prims.hasEq U_zero FStar.UInt128.uint128))
  :named assumption_FStar.UInt128.uint128__uu___haseq))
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
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 239 (Term_constr_id (FStar.UInt128.Mkuint128 @x0 @x1)))
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid constructor_distinct_FStar.UInt128.Mkuint128))
  :named constructor_distinct_FStar.UInt128.Mkuint128))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (= 233 (Term_constr_id FStar.UInt128.uint128)) :named constructor_distinct_FStar.UInt128.uint128))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_elim_FStar.UInt128.Mkuint128))
  :named data_elim_FStar.UInt128.Mkuint128))
; data constructor typing intro
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value)))
     (HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :pattern ((HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_typing_intro_FStar.UInt128.Mkuint128@tok))
  :named data_typing_intro_FStar.UInt128.Mkuint128@tok))
; Equation for FStar.UInt128.n
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
     (FStar.UInt128.n @u0)
     (BoxInt 128))
    :pattern
     (;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
      (FStar.UInt128.n @u0))
    :qid equation_FStar.UInt128.n))
  :named equation_FStar.UInt128.n))
; Equation for FStar.UInt128.t
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
     (FStar.UInt128.t @u0)
     FStar.UInt128.uint128)
    :pattern
     (;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
      (FStar.UInt128.t @u0))
    :qid equation_FStar.UInt128.t))
  :named equation_FStar.UInt128.t))
; Equation for FStar.UInt128.uu___0
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (= FStar.UInt128.uu___0 Tm_unit) :named equation_FStar.UInt128.uu___0))
; Equation for FStar.UInt128.uu___1
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (= FStar.UInt128.uu___1 Tm_unit) :named equation_FStar.UInt128.uu___1))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; inversion axiom
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.UInt128.uint128) (is-FStar.UInt128.Mkuint128 @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.UInt128.uint128))
    :qid fuel_guarded_inversion_FStar.UInt128.uint128))
  :named fuel_guarded_inversion_FStar.UInt128.uint128))
; function token typing
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___0
   (Prims.squash (FStar.Pervasives.ambient U_zero Prims.int (FStar.UInt128.n Dummy_value))))
  :named function_token_typing_FStar.UInt128.uu___0))
; function token typing
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___1
   (Prims.squash
    (FStar.Pervasives.ambient
     (U_succ U_zero)
     Tm_refine_9d6af3f3535473623f7aec2f0501897f
     (FStar.UInt128.t Dummy_value))))
  :named function_token_typing_FStar.UInt128.uu___1))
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
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (HasType FStar.UInt128.uint128 (Tm_type U_zero)) :named kinding_FStar.UInt128.uint128@tok))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@high (FStar.UInt128.Mkuint128 @x0 @x1)) @x1)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@high))
  :named projection_inverse_FStar.UInt128.Mkuint128_@high))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@low (FStar.UInt128.Mkuint128 @x0 @x1)) @x0)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@low))
  :named projection_inverse_FStar.UInt128.Mkuint128_@low))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.UInt128.Mkuint128 @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.UInt128.Mkuint128 @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid subterm_ordering_FStar.UInt128.Mkuint128))
  :named subterm_ordering_FStar.UInt128.Mkuint128))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ambient; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(144,4-144,11); use=FStar.Pervasives.fsti(144,4-144,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Pervasives.ambient @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Pervasives.ambient @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.ambient))
  :named typing_FStar.Pervasives.ambient))
; free var typing
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.n @u0) Prims.int)
    :pattern ((FStar.UInt128.n @u0))
    :qid typing_FStar.UInt128.n))
  :named typing_FStar.UInt128.n))
; free var typing
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.t @u0) Tm_refine_9d6af3f3535473623f7aec2f0501897f)
    :pattern ((FStar.UInt128.t @u0))
    :qid typing_FStar.UInt128.t))
  :named typing_FStar.UInt128.t))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___0
   (Prims.squash (FStar.Pervasives.ambient U_zero Prims.int (FStar.UInt128.n Dummy_value))))
  :named typing_FStar.UInt128.uu___0))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___1
   (Prims.squash
    (FStar.Pervasives.ambient
     (U_succ U_zero)
     Tm_refine_9d6af3f3535473623f7aec2f0501897f
     (FStar.UInt128.t Dummy_value))))
  :named typing_FStar.UInt128.uu___1))
; free var typing
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt64.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt64.t @u0))
    :qid typing_FStar.UInt64.t))
  :named typing_FStar.UInt64.t))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (c: Prims.nat) (d: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (a + b) * (c + d) == a * c + a * d + b * c + b * d ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let product_sums’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1072,63-1072,65)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt128.fst(1072,8-1072,60); use=FStar.UInt128.fst(1072,63-1072,65)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1072,8-1072,60); use=FStar.UInt128.fst(1072,63-1072,65)
               (=
                (Prims.op_Star (Prims.op_Addition @x0 @x1) (Prims.op_Addition @x2 @x3))
                (Prims.op_Addition
                 (Prims.op_Addition
                  (Prims.op_Addition (Prims.op_Star @x0 @x2) (Prims.op_Star @x0 @x3))
                  (Prims.op_Star @x1 @x2))
                 (Prims.op_Star @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1072,63-1072,65)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1072,63-1072,65)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1072,63-1072,65)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1072,63-1072,65)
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

; QUERY ID: (FStar.UInt128.product_sums, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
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
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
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
; Encoding query formula : forall (xl: FStar.UInt.uint_t 32)
;   (xh: FStar.UInt.uint_t 32)
;   (yl: FStar.UInt.uint_t 32)
;   (yh: FStar.UInt.uint_t 32).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (xl + xh * Prims.pow2 32) * (yl + yh * Prims.pow2 32) ==
;         xl * yl + xl * yh * Prims.pow2 32 + xh * yl * Prims.pow2 32 + xh * yh * Prims.pow2 64 ==>
;         p pure_result) ==>
;     xh >= 0 /\
;     (forall (pure_result: Prims.unit).
;         xh >= 0 ==>
;         Prims.pow2 32 >= 0 /\
;         (forall (pure_result: Prims.unit).
;             Prims.pow2 32 >= 0 ==>
;             xh * Prims.pow2 32 >= 0 /\
;             (forall (pure_result: Prims.unit).
;                 xh * Prims.pow2 32 >= 0 ==>
;                 (FStar.UInt.size xl 32 ==> xl >= 0) /\
;                 (forall (any_result: FStar.UInt.uint_t 32).
;                     xl == any_result ==>
;                     xh * Prims.pow2 32 >= 0 /\
;                     (forall (return_val: Prims.nat).
;                         return_val == xh * Prims.pow2 32 ==>
;                         (FStar.UInt.size yl 32 ==> yl >= 0) /\
;                         (forall (any_result: FStar.UInt.uint_t 32).
;                             yl == any_result ==>
;                             yh * Prims.pow2 32 >= 0 /\
;                             (forall (return_val: Prims.nat).
;                                 return_val == yh * Prims.pow2 32 ==>
;                                 (forall (pure_result: Prims.unit).
;                                     (xl + xh * Prims.pow2 32) * (yl + yh * Prims.pow2 32) ==
;                                     xl * yl + xl * (yh * Prims.pow2 32) + xh * Prims.pow2 32 * yl +
;                                     xh * Prims.pow2 32 * (yh * Prims.pow2 32) ==>
;                                     (forall (pure_result: Prims.unit).
;                                         xh * Prims.pow2 32 * yl == xh * yl * Prims.pow2 32 ==>
;                                         xl * (yh * Prims.pow2 32) == xl * yh * Prims.pow2 32 /\
;                                         (forall (pure_result: Prims.unit).
;                                             xl * (yh * Prims.pow2 32) == xl * yh * Prims.pow2 32 ==>
;                                             (forall (pure_result: Prims.unit).
;                                                 Prims.pow2 32 * Prims.pow2 32 = Prims.pow2 64 ==>
;                                                 xh * Prims.pow2 32 * (yh * Prims.pow2 32) ==
;                                                 xh * yh * Prims.pow2 64 /\
;                                                 (forall (pure_result: Prims.unit).
;                                                     xh * Prims.pow2 32 * (yh * Prims.pow2 32) ==
;                                                     xh * yh * Prims.pow2 64 ==>
;                                                     p pure_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let u64_32_product’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
       (HasType @x1 (FStar.UInt.uint_t (BoxInt 32)))
       (HasType @x2 (FStar.UInt.uint_t (BoxInt 32)))
       (HasType @x3 (FStar.UInt.uint_t (BoxInt 32))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1079,2-1086,65)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt128.fst(1075,8-1076,76); use=FStar.UInt128.fst(1079,2-1086,65)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1075,8-1076,76); use=FStar.UInt128.fst(1079,2-1086,65)
               (=
                (Prims.op_Star
                 (Prims.op_Addition @x0 (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32))))
                 (Prims.op_Addition @x2 (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32)))))
                (Prims.op_Addition
                 (Prims.op_Addition
                  (Prims.op_Addition
                   (Prims.op_Star @x0 @x2)
                   (Prims.op_Star (Prims.op_Star @x0 @x3) (Prims.pow2 (BoxInt 32))))
                  (Prims.op_Star (Prims.op_Star @x1 @x2) (Prims.pow2 (BoxInt 32))))
                 (Prims.op_Star (Prims.op_Star @x1 @x3) (Prims.pow2 (BoxInt 64)))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1079,2-1086,65)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1079,2-1086,65)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1079,2-1086,65)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1079,2-1086,65)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1079,2-1079,8)
         (and
          ;; def=FStar.UInt128.fst(1079,9-1079,18); use=FStar.UInt128.fst(1079,2-1079,8)
          (or
           label_3
           ;; def=FStar.UInt128.fst(1079,9-1079,18); use=FStar.UInt128.fst(1079,2-1079,8)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1079,2-1079,8)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.UInt128.fst(1079,9-1079,18); use=FStar.UInt128.fst(1079,2-1079,8)
              (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1080,2-1080,8)
             (and
              ;; def=FStar.UInt128.fst(1080,9-1080,23); use=FStar.UInt128.fst(1080,2-1080,8)
              (or
               label_4
               ;; def=FStar.UInt128.fst(1080,9-1080,23); use=FStar.UInt128.fst(1080,2-1080,8)
               (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1080,2-1080,8)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.unit)
                  ;; def=FStar.UInt128.fst(1080,9-1080,23); use=FStar.UInt128.fst(1080,2-1080,8)
                  (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1081,2-1081,8)
                 (and
                  ;; def=FStar.UInt128.fst(1081,9-1081,26); use=FStar.UInt128.fst(1081,2-1081,8)
                  (or
                   label_5
                   ;; def=FStar.UInt128.fst(1081,9-1081,26); use=FStar.UInt128.fst(1081,2-1081,8)
                   (>=
                    (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32))))
                    (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1081,2-1081,8)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.unit)
                      ;; def=FStar.UInt128.fst(1081,9-1081,26); use=FStar.UInt128.fst(1081,2-1081,8)
                      (>=
                       (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32))))
                       (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1079,2-1086,65)
                     (and
                      (implies
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1082,15-1082,17)
                       (Valid
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1082,15-1082,17)
                        (FStar.UInt.size @x0 (BoxInt 32)))
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,15-1082,17)
                       (or
                        label_6
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,15-1082,17)
                        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1079,2-1086,65)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 (FStar.UInt.uint_t (BoxInt 32)))
                          ;; def=FStar.UInt128.fst(1071,18-1078,21); use=FStar.UInt128.fst(1079,2-1086,65)
                          (= @x0 @x8))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1079,2-1086,65)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,18-1082,30)
                          (or
                           label_7
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,18-1082,30)
                           (>=
                            (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32))))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1079,2-1086,65)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1079,2-1086,65)
                              (= @x9 (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32)))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1079,2-1086,65)
                             (and
                              (implies
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1082,31-1082,33)
                               (Valid
                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1082,31-1082,33)
                                (FStar.UInt.size @x2 (BoxInt 32)))
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,31-1082,33)
                               (or
                                label_8
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,31-1082,33)
                                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1079,2-1086,65)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 (FStar.UInt.uint_t (BoxInt 32)))
                                  ;; def=FStar.UInt128.fst(1071,22-1078,27); use=FStar.UInt128.fst(1079,2-1086,65)
                                  (= @x2 @x10))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1079,2-1086,65)
                                 (and
                                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,34-1082,46)
                                  (or
                                   label_9
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1082,34-1082,46)
                                   (>=
                                    (BoxInt_proj_0 (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32))))
                                    (BoxInt_proj_0 (BoxInt 0))))
                                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1079,2-1086,65)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.nat)
                                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1079,2-1086,65)
                                      (= @x11 (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32)))))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1082,2-1082,14)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.unit)
                                         ;; def=FStar.UInt128.fst(1072,8-1072,60); use=FStar.UInt128.fst(1082,2-1082,14)
                                         (=
                                          (Prims.op_Star
                                           (Prims.op_Addition
                                            @x0
                                            (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32))))
                                           (Prims.op_Addition
                                            @x2
                                            (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32)))))
                                          (Prims.op_Addition
                                           (Prims.op_Addition
                                            (Prims.op_Addition
                                             (Prims.op_Star @x0 @x2)
                                             (Prims.op_Star
                                              @x0
                                              (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32)))))
                                            (Prims.op_Star
                                             (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32)))
                                             @x2))
                                           (Prims.op_Star
                                            (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32)))
                                            (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32)))))))
                                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1083,2-1083,16)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 Prims.unit)
                                            ;; def=FStar.UInt128.fst(603,40-603,64); use=FStar.UInt128.fst(1083,2-1083,16)
                                            (=
                                             (Prims.op_Star
                                              (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32)))
                                              @x2)
                                             (Prims.op_Star
                                              (Prims.op_Star @x1 @x2)
                                              (Prims.pow2 (BoxInt 32)))))
                                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1084,2-1084,8)
                                           (and
                                            ;; def=FStar.UInt128.fst(1084,9-1084,53); use=FStar.UInt128.fst(1084,2-1084,8)
                                            (or
                                             label_10
                                             ;; def=FStar.UInt128.fst(1084,9-1084,53); use=FStar.UInt128.fst(1084,2-1084,8)
                                             (=
                                              (Prims.op_Star
                                               @x0
                                               (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32))))
                                              (Prims.op_Star
                                               (Prims.op_Star @x0 @x3)
                                               (Prims.pow2 (BoxInt 32)))))
                                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1084,2-1084,8)
                                            (forall ((@x14 Term))
                                             (! (implies
                                               (and
                                                (HasType @x14 Prims.unit)
                                                ;; def=FStar.UInt128.fst(1084,9-1084,53); use=FStar.UInt128.fst(1084,2-1084,8)
                                                (=
                                                 (Prims.op_Star
                                                  @x0
                                                  (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32))))
                                                 (Prims.op_Star
                                                  (Prims.op_Star @x0 @x3)
                                                  (Prims.pow2 (BoxInt 32)))))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1085,7-1085,16)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.unit)
                                                   ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(1085,7-1085,16)
                                                   (=
                                                    (Prims.op_Star
                                                     (Prims.pow2 (BoxInt 32))
                                                     (Prims.pow2 (BoxInt 32)))
                                                    (Prims.pow2 (BoxInt 64))))
                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1086,2-1086,8)
                                                  (and
                                                   ;; def=FStar.UInt128.fst(1086,9-1086,65); use=FStar.UInt128.fst(1086,2-1086,8)
                                                   (or
                                                    label_11
                                                    ;; def=FStar.UInt128.fst(1086,9-1086,65); use=FStar.UInt128.fst(1086,2-1086,8)
                                                    (=
                                                     (Prims.op_Star
                                                      (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32)))
                                                      (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32))))
                                                     (Prims.op_Star
                                                      (Prims.op_Star @x1 @x3)
                                                      (Prims.pow2 (BoxInt 64)))))
                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1086,2-1086,8)
                                                   (forall ((@x16 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x16 Prims.unit)
                                                       ;; def=FStar.UInt128.fst(1086,9-1086,65); use=FStar.UInt128.fst(1086,2-1086,8)
                                                       (=
                                                        (Prims.op_Star
                                                         (Prims.op_Star @x1 (Prims.pow2 (BoxInt 32)))
                                                         (Prims.op_Star @x3 (Prims.pow2 (BoxInt 32))))
                                                        (Prims.op_Star
                                                         (Prims.op_Star @x1 @x3)
                                                         (Prims.pow2 (BoxInt 64)))))
                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1086,2-1086,8)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1086,2-1086,8)
                                                       (ApplyTT @x4 @x16)))
                                                     :qid @query.14))))
                                                 :qid @query.13)))
                                              :qid @query.12))))
                                          :qid @query.11)))
                                       :qid @query.10)))
                                    :qid @query.9))))
                                :qid @query.8))))
                            :qid @query.7))))
                        :qid @query.6))))
                    :qid @query.5))))
                :qid @query.4))))
            :qid @query.3))))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 12500000)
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

; QUERY ID: (FStar.UInt128.u64_32_product, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.h32 (Term) Term)
(declare-fun FStar.UInt128.l32 (Term) Term)
(declare-fun FStar.UInt128.mul32_bound (Term Term) Term)
(declare-fun FStar.UInt128.phh (Term Term) Term)
(declare-fun FStar.UInt128.phl (Term Term) Term)
(declare-fun FStar.UInt128.plh (Term Term) Term)
(declare-fun FStar.UInt128.pll (Term Term) Term)
(declare-fun FStar.UInt128.pll_h (Term Term) Term)
(declare-fun FStar.UInt128.pll_l (Term Term) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_87d0cffdbbb3c12d99524884e5fb071c (Term Term) Term)
(declare-fun Tm_refine_d12ff0579459f51559539386c837ad74 () Term)
; Equation for FStar.UInt128.h32
;;; Fact-ids: Name FStar.UInt128.h32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(986,4-986,7); use=FStar.UInt128.fst(986,4-986,7)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.h32 @x0) (Prims.op_Division @x0 (Prims.pow2 (BoxInt 32))))
    :pattern ((FStar.UInt128.h32 @x0))
    :qid equation_FStar.UInt128.h32))
  :named equation_FStar.UInt128.h32))
; Equation for FStar.UInt128.l32
;;; Fact-ids: Name FStar.UInt128.l32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(985,4-985,7); use=FStar.UInt128.fst(985,4-985,7)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.l32 @x0) (Prims.op_Modulus @x0 (Prims.pow2 (BoxInt 32))))
    :pattern ((FStar.UInt128.l32 @x0))
    :qid equation_FStar.UInt128.l32))
  :named equation_FStar.UInt128.l32))
; Equation for FStar.UInt128.mul32_bound
;;; Fact-ids: Name FStar.UInt128.mul32_bound; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(990,4-990,15); use=FStar.UInt128.fst(990,4-990,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.mul32_bound @x0 @x1) (Prims.op_Star @x0 @x1))
    :pattern ((FStar.UInt128.mul32_bound @x0 @x1))
    :qid equation_FStar.UInt128.mul32_bound))
  :named equation_FStar.UInt128.mul32_bound))
; Equation for FStar.UInt128.phh
;;; Fact-ids: Name FStar.UInt128.phh; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1000,4-1000,7); use=FStar.UInt128.fst(1000,4-1000,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.phh @x0 @x1)
     (FStar.UInt128.mul32_bound
      (FStar.UInt128.h32 (FStar.UInt64.v @x0))
      (FStar.UInt128.h32 (FStar.UInt64.v @x1))))
    :pattern ((FStar.UInt128.phh @x0 @x1))
    :qid equation_FStar.UInt128.phh))
  :named equation_FStar.UInt128.phh))
; Equation for FStar.UInt128.phl
;;; Fact-ids: Name FStar.UInt128.phl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(998,4-998,7); use=FStar.UInt128.fst(998,4-998,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.phl @x0 @x1)
     (FStar.UInt128.mul32_bound
      (FStar.UInt128.h32 (FStar.UInt64.v @x0))
      (FStar.UInt128.l32 (FStar.UInt64.v @x1))))
    :pattern ((FStar.UInt128.phl @x0 @x1))
    :qid equation_FStar.UInt128.phl))
  :named equation_FStar.UInt128.phl))
; Equation for FStar.UInt128.plh
;;; Fact-ids: Name FStar.UInt128.plh; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(996,4-996,7); use=FStar.UInt128.fst(996,4-996,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.plh @x0 @x1)
     (FStar.UInt128.mul32_bound
      (FStar.UInt128.l32 (FStar.UInt64.v @x0))
      (FStar.UInt128.h32 (FStar.UInt64.v @x1))))
    :pattern ((FStar.UInt128.plh @x0 @x1))
    :qid equation_FStar.UInt128.plh))
  :named equation_FStar.UInt128.plh))
; Equation for FStar.UInt128.pll
;;; Fact-ids: Name FStar.UInt128.pll; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(994,4-994,7); use=FStar.UInt128.fst(994,4-994,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.pll @x0 @x1)
     (FStar.UInt128.mul32_bound
      (FStar.UInt128.l32 (FStar.UInt64.v @x0))
      (FStar.UInt128.l32 (FStar.UInt64.v @x1))))
    :pattern ((FStar.UInt128.pll @x0 @x1))
    :qid equation_FStar.UInt128.pll))
  :named equation_FStar.UInt128.pll))
; Equation for FStar.UInt128.pll_h
;;; Fact-ids: Name FStar.UInt128.pll_h; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1005,4-1005,9); use=FStar.UInt128.fst(1005,4-1005,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.pll_h @x0 @x1) (FStar.UInt128.h32 (FStar.UInt128.pll @x0 @x1)))
    :pattern ((FStar.UInt128.pll_h @x0 @x1))
    :qid equation_FStar.UInt128.pll_h))
  :named equation_FStar.UInt128.pll_h))
; Equation for FStar.UInt128.pll_l
;;; Fact-ids: Name FStar.UInt128.pll_l; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1003,4-1003,9); use=FStar.UInt128.fst(1003,4-1003,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.pll_l @x0 @x1) (FStar.UInt128.l32 (FStar.UInt128.pll @x0 @x1)))
    :pattern ((FStar.UInt128.pll_l @x0 @x1))
    :qid equation_FStar.UInt128.pll_l))
  :named equation_FStar.UInt128.pll_l))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
; haseq for Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0))))
    :qid haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; haseq for Tm_refine_87d0cffdbbb3c12d99524884e5fb071c
;;; Fact-ids: Name FStar.UInt128.mul32_bound; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(989,4-989,61); use=FStar.UInt128.fst(990,4-990,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x0 @x1))))
    :qid haseqTm_refine_87d0cffdbbb3c12d99524884e5fb071c))
  :named haseqTm_refine_87d0cffdbbb3c12d99524884e5fb071c))
; haseq for Tm_refine_d12ff0579459f51559539386c837ad74
;;; Fact-ids: Name FStar.UInt128.pll; Namespace FStar.UInt128
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d12ff0579459f51559539386c837ad74))
   (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t (BoxInt 64)))))
  :named haseqTm_refine_d12ff0579459f51559539386c837ad74))
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fsti(63,11-63,33)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fsti(68,11-68,33)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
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
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fsti(59,21-59,28)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2)))
    :qid refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.mul32_bound; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(989,4-989,61); use=FStar.UInt128.fst(990,4-990,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=FStar.UInt128.fst(989,21-989,46); use=FStar.UInt128.fst(990,4-990,15)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Subtraction
         (Prims.op_Subtraction (Prims.pow2 (BoxInt 64)) (Prims.pow2 (BoxInt 32)))
         (BoxInt 1))))
      ;; def=FStar.UInt128.fst(989,50-989,60); use=FStar.UInt128.fst(990,4-990,15)
      (= @x1 (Prims.op_Star @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_87d0cffdbbb3c12d99524884e5fb071c))
  :named refinement_interpretation_Tm_refine_87d0cffdbbb3c12d99524884e5fb071c))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.pll; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(994,23-994,66); use=FStar.UInt128.fst(994,23-994,66)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d12ff0579459f51559539386c837ad74)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t (BoxInt 64)))
      ;; def=FStar.UInt128.fst(994,40-994,65); use=FStar.UInt128.fst(994,40-994,65)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Subtraction
         (Prims.op_Subtraction (Prims.pow2 (BoxInt 64)) (Prims.pow2 (BoxInt 32)))
         (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d12ff0579459f51559539386c837ad74))
    :qid refinement_interpretation_Tm_refine_d12ff0579459f51559539386c837ad74))
  :named refinement_interpretation_Tm_refine_d12ff0579459f51559539386c837ad74))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.mul32_bound; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(989,4-989,61); use=FStar.UInt128.fst(990,4-990,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_87d0cffdbbb3c12d99524884e5fb071c))
  :named refinement_kinding_Tm_refine_87d0cffdbbb3c12d99524884e5fb071c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.pll; Namespace FStar.UInt128
(assert
 (! (HasType Tm_refine_d12ff0579459f51559539386c837ad74 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d12ff0579459f51559539386c837ad74))
; free var typing
;;; Fact-ids: Name FStar.UInt128.h32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(986,4-986,7); use=FStar.UInt128.fst(986,4-986,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt128.h32 @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt128.h32 @x0))
    :qid typing_FStar.UInt128.h32))
  :named typing_FStar.UInt128.h32))
; free var typing
;;; Fact-ids: Name FStar.UInt128.l32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(985,4-985,7); use=FStar.UInt128.fst(985,4-985,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt128.l32 @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt128.l32 @x0))
    :qid typing_FStar.UInt128.l32))
  :named typing_FStar.UInt128.l32))
; free var typing
;;; Fact-ids: Name FStar.UInt128.mul32_bound; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(990,4-990,15); use=FStar.UInt128.fst(990,4-990,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
      (HasType @x1 (FStar.UInt.uint_t (BoxInt 32))))
     (HasType
      (FStar.UInt128.mul32_bound @x0 @x1)
      (Tm_refine_87d0cffdbbb3c12d99524884e5fb071c @x0 @x1)))
    :pattern ((FStar.UInt128.mul32_bound @x0 @x1))
    :qid typing_FStar.UInt128.mul32_bound))
  :named typing_FStar.UInt128.mul32_bound))
; free var typing
;;; Fact-ids: Name FStar.UInt128.phh; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1000,4-1000,7); use=FStar.UInt128.fst(1000,4-1000,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.phh @x0 @x1) Tm_refine_d12ff0579459f51559539386c837ad74))
    :pattern ((FStar.UInt128.phh @x0 @x1))
    :qid typing_FStar.UInt128.phh))
  :named typing_FStar.UInt128.phh))
; free var typing
;;; Fact-ids: Name FStar.UInt128.phl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(998,4-998,7); use=FStar.UInt128.fst(998,4-998,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.phl @x0 @x1) Tm_refine_d12ff0579459f51559539386c837ad74))
    :pattern ((FStar.UInt128.phl @x0 @x1))
    :qid typing_FStar.UInt128.phl))
  :named typing_FStar.UInt128.phl))
; free var typing
;;; Fact-ids: Name FStar.UInt128.plh; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(996,4-996,7); use=FStar.UInt128.fst(996,4-996,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.plh @x0 @x1) Tm_refine_d12ff0579459f51559539386c837ad74))
    :pattern ((FStar.UInt128.plh @x0 @x1))
    :qid typing_FStar.UInt128.plh))
  :named typing_FStar.UInt128.plh))
; free var typing
;;; Fact-ids: Name FStar.UInt128.pll; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(994,4-994,7); use=FStar.UInt128.fst(994,4-994,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.pll @x0 @x1) Tm_refine_d12ff0579459f51559539386c837ad74))
    :pattern ((FStar.UInt128.pll @x0 @x1))
    :qid typing_FStar.UInt128.pll))
  :named typing_FStar.UInt128.pll))
; free var typing
;;; Fact-ids: Name FStar.UInt128.pll_h; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1005,4-1005,9); use=FStar.UInt128.fst(1005,4-1005,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.pll_h @x0 @x1) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt128.pll_h @x0 @x1))
    :qid typing_FStar.UInt128.pll_h))
  :named typing_FStar.UInt128.pll_h))
; free var typing
;;; Fact-ids: Name FStar.UInt128.pll_l; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1003,4-1003,9); use=FStar.UInt128.fst(1003,4-1003,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.pll_l @x0 @x1) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt128.pll_l @x0 @x1))
    :qid typing_FStar.UInt128.pll_l))
  :named typing_FStar.UInt128.pll_l))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(51,4-51,5); use=FStar.UInt64.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.v x * FStar.UInt64.v y ==
;         FStar.UInt128.phh x y * Prims.pow2 64 +
;         (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) * Prims.pow2 32 +
;         FStar.UInt128.pll_l x y ==>
;         p pure_result) ==>
;     FStar.UInt64.v x ==
;     FStar.UInt128.l32 (FStar.UInt64.v x) + FStar.UInt128.h32 (FStar.UInt64.v x) * Prims.pow2 32 /\
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.v x ==
;         FStar.UInt128.l32 (FStar.UInt64.v x) + FStar.UInt128.h32 (FStar.UInt64.v x) * Prims.pow2 32 ==>
;         FStar.UInt64.v y ==
;         FStar.UInt128.l32 (FStar.UInt64.v y) + FStar.UInt128.h32 (FStar.UInt64.v y) * Prims.pow2 32 /\
;         (forall (pure_result: Prims.unit).
;             FStar.UInt64.v y ==
;             FStar.UInt128.l32 (FStar.UInt64.v y) +
;             FStar.UInt128.h32 (FStar.UInt64.v y) * Prims.pow2 32 ==>
;             (forall (pure_result: Prims.unit).
;                 (FStar.UInt128.l32 (FStar.UInt64.v x) +
;                   FStar.UInt128.h32 (FStar.UInt64.v x) * Prims.pow2 32) *
;                 (FStar.UInt128.l32 (FStar.UInt64.v y) +
;                   FStar.UInt128.h32 (FStar.UInt64.v y) * Prims.pow2 32) ==
;                 FStar.UInt128.l32 (FStar.UInt64.v x) * FStar.UInt128.l32 (FStar.UInt64.v y) +
;                 FStar.UInt128.l32 (FStar.UInt64.v x) * FStar.UInt128.h32 (FStar.UInt64.v y) *
;                 Prims.pow2 32 +
;                 FStar.UInt128.h32 (FStar.UInt64.v x) * FStar.UInt128.l32 (FStar.UInt64.v y) *
;                 Prims.pow2 32 +
;                 FStar.UInt128.h32 (FStar.UInt64.v x) * FStar.UInt128.h32 (FStar.UInt64.v y) *
;                 Prims.pow2 64 ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let product_expand’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1093,2-1095,80)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(1090,8-1092,40); use=FStar.UInt128.fst(1093,2-1095,80)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1090,8-1092,40); use=FStar.UInt128.fst(1093,2-1095,80)
               (=
                (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (Prims.op_Addition
                 (Prims.op_Addition
                  (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 64)))
                  (Prims.op_Star
                   (Prims.op_Addition
                    (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                    (FStar.UInt128.pll_h @x0 @x1))
                   (Prims.pow2 (BoxInt 32))))
                 (FStar.UInt128.pll_l @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1093,2-1095,80)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1093,2-1095,80)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1093,2-1095,80)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1093,2-1095,80)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1093,2-1093,8)
         (and
          ;; def=FStar.UInt128.fst(1093,9-1093,61); use=FStar.UInt128.fst(1093,2-1093,8)
          (or
           label_3
           ;; def=FStar.UInt128.fst(1093,9-1093,61); use=FStar.UInt128.fst(1093,2-1093,8)
           (=
            (FStar.UInt64.v @x0)
            (Prims.op_Addition
             (FStar.UInt128.l32 (FStar.UInt64.v @x0))
             (Prims.op_Star (FStar.UInt128.h32 (FStar.UInt64.v @x0)) (Prims.pow2 (BoxInt 32))))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1093,2-1093,8)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.UInt128.fst(1093,9-1093,61); use=FStar.UInt128.fst(1093,2-1093,8)
              (=
               (FStar.UInt64.v @x0)
               (Prims.op_Addition
                (FStar.UInt128.l32 (FStar.UInt64.v @x0))
                (Prims.op_Star (FStar.UInt128.h32 (FStar.UInt64.v @x0)) (Prims.pow2 (BoxInt 32))))))
             ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1094,2-1094,8)
             (and
              ;; def=FStar.UInt128.fst(1094,9-1094,61); use=FStar.UInt128.fst(1094,2-1094,8)
              (or
               label_4
               ;; def=FStar.UInt128.fst(1094,9-1094,61); use=FStar.UInt128.fst(1094,2-1094,8)
               (=
                (FStar.UInt64.v @x1)
                (Prims.op_Addition
                 (FStar.UInt128.l32 (FStar.UInt64.v @x1))
                 (Prims.op_Star (FStar.UInt128.h32 (FStar.UInt64.v @x1)) (Prims.pow2 (BoxInt 32))))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1094,2-1094,8)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.unit)
                  ;; def=FStar.UInt128.fst(1094,9-1094,61); use=FStar.UInt128.fst(1094,2-1094,8)
                  (=
                   (FStar.UInt64.v @x1)
                   (Prims.op_Addition
                    (FStar.UInt128.l32 (FStar.UInt64.v @x1))
                    (Prims.op_Star (FStar.UInt128.h32 (FStar.UInt64.v @x1)) (Prims.pow2 (BoxInt 32))))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1095,2-1095,16)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.UInt128.fst(1075,8-1076,76); use=FStar.UInt128.fst(1095,2-1095,16)
                     (=
                      (Prims.op_Star
                       (Prims.op_Addition
                        (FStar.UInt128.l32 (FStar.UInt64.v @x0))
                        (Prims.op_Star
                         (FStar.UInt128.h32 (FStar.UInt64.v @x0))
                         (Prims.pow2 (BoxInt 32))))
                       (Prims.op_Addition
                        (FStar.UInt128.l32 (FStar.UInt64.v @x1))
                        (Prims.op_Star
                         (FStar.UInt128.h32 (FStar.UInt64.v @x1))
                         (Prims.pow2 (BoxInt 32)))))
                      (Prims.op_Addition
                       (Prims.op_Addition
                        (Prims.op_Addition
                         (Prims.op_Star
                          (FStar.UInt128.l32 (FStar.UInt64.v @x0))
                          (FStar.UInt128.l32 (FStar.UInt64.v @x1)))
                         (Prims.op_Star
                          (Prims.op_Star
                           (FStar.UInt128.l32 (FStar.UInt64.v @x0))
                           (FStar.UInt128.h32 (FStar.UInt64.v @x1)))
                          (Prims.pow2 (BoxInt 32))))
                        (Prims.op_Star
                         (Prims.op_Star
                          (FStar.UInt128.h32 (FStar.UInt64.v @x0))
                          (FStar.UInt128.l32 (FStar.UInt64.v @x1)))
                         (Prims.pow2 (BoxInt 32))))
                       (Prims.op_Star
                        (Prims.op_Star
                         (FStar.UInt128.h32 (FStar.UInt64.v @x0))
                         (FStar.UInt128.h32 (FStar.UInt64.v @x1)))
                        (Prims.pow2 (BoxInt 64))))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1095,2-1095,16)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1095,2-1095,16)
                     (ApplyTT @x2 @x5)))
                   :qid @query.5)))
                :qid @query.4))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.product_expand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;       (forall (return_val: Prims.nonzero).
;           return_val == Prims.pow2 64 ==>
;           (forall (any_result: Prims.int).
;               FStar.UInt64.v x * FStar.UInt64.v y % Prims.pow2 64 == any_result ==>
;               Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.UInt64.v x * FStar.UInt64.v y % Prims.pow2 64 ==
;           ((FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) * Prims.pow2 32 +
;             FStar.UInt128.pll_l x y) %
;           Prims.pow2 64 ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.UInt64.v x * FStar.UInt64.v y ==
;           FStar.UInt128.phh x y * Prims.pow2 64 +
;           (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) * Prims.pow2 32 +
;           FStar.UInt128.pll_l x y ==>
;           (forall (pure_result: Prims.unit).
;               ((FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) *
;                 Prims.pow2 32 +
;                 FStar.UInt128.pll_l x y +
;                 FStar.UInt128.phh x y * Prims.pow2 64) %
;               Prims.pow2 64 =
;               ((FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) *
;                 Prims.pow2 32 +
;                 FStar.UInt128.pll_l x y) %
;               Prims.pow2 64 ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let product_low_expand’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1100,2-1101,97); use=FStar.UInt128.fst(1100,2-1101,97)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1100,2-1101,97)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1100,2-1101,97)
            (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1098,31-1098,38)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1100,2-1101,97)
             (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1100,2-1101,97)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.nonzero)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1100,2-1101,97)
               (= @x3 (Prims.pow2 (BoxInt 64))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1100,2-1101,97)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.int)
                  ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1100,2-1101,97)
                  (=
                   (Prims.op_Modulus
                    (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                    (Prims.pow2 (BoxInt 64)))
                   @x4)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1100,2-1101,97)
                  (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1099,62-1099,69)
                 (or
                  label_2
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1100,2-1101,97)
                  (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1100,2-1101,97)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(1098,8-1099,70); use=FStar.UInt128.fst(1100,2-1101,97)
               (or
                label_4
                ;; def=FStar.UInt128.fst(1098,8-1099,70); use=FStar.UInt128.fst(1100,2-1101,97)
                (=
                 (Prims.op_Modulus
                  (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                  (Prims.pow2 (BoxInt 64)))
                 (Prims.op_Modulus
                  (Prims.op_Addition
                   (Prims.op_Star
                    (Prims.op_Addition
                     (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                     (FStar.UInt128.pll_h @x0 @x1))
                    (Prims.pow2 (BoxInt 32)))
                   (FStar.UInt128.pll_l @x0 @x1))
                  (Prims.pow2 (BoxInt 64))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1100,2-1101,97)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1100,2-1101,97)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1100,2-1101,97)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1100,2-1101,97)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1100,2-1100,16)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.UInt128.fst(1090,8-1092,40); use=FStar.UInt128.fst(1100,2-1100,16)
              (=
               (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
               (Prims.op_Addition
                (Prims.op_Addition
                 (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 64)))
                 (Prims.op_Star
                  (Prims.op_Addition
                   (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                   (FStar.UInt128.pll_h @x0 @x1))
                  (Prims.pow2 (BoxInt 32))))
                (FStar.UInt128.pll_l @x0 @x1))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1101,7-1101,21)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.Math.Lemmas.fsti(193,51-193,76); use=FStar.UInt128.fst(1101,7-1101,21)
                 (=
                  (Prims.op_Modulus
                   (Prims.op_Addition
                    (Prims.op_Addition
                     (Prims.op_Star
                      (Prims.op_Addition
                       (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                       (FStar.UInt128.pll_h @x0 @x1))
                      (Prims.pow2 (BoxInt 32)))
                     (FStar.UInt128.pll_l @x0 @x1))
                    (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 64))))
                   (Prims.pow2 (BoxInt 64)))
                  (Prims.op_Modulus
                   (Prims.op_Addition
                    (Prims.op_Star
                     (Prims.op_Addition
                      (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                      (FStar.UInt128.pll_h @x0 @x1))
                     (Prims.pow2 (BoxInt 32)))
                    (FStar.UInt128.pll_l @x0 @x1))
                   (Prims.pow2 (BoxInt 64)))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1101,7-1101,21)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1101,7-1101,21)
                 (ApplyTT @x2 @x4)))
               :qid @query.7)))
            :qid @query.6)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.product_low_expand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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

; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (k > 0 ==> k <> 0) /\
;       (forall (any_result: Prims.pos).
;           k == any_result ==>
;           (forall (any_result: Prims.int).
;               m % k == any_result ==>
;               (forall (any_result: Prims.int).
;                   n + m % k == any_result ==>
;                   (k > 0 ==> k <> 0) /\
;                   (forall (any_result: Prims.pos).
;                       k == any_result ==>
;                       (forall (any_result: Prims.int).
;                           (n + m % k) % k == any_result ==> k > 0 ==> k <> 0)))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). (n + m % k) % k == (n + m) % k ==> p pure_result) ==>
;       (k > 0 ==> k >= 0 /\ k > 0) /\
;       (forall (any_result: Prims.pos).
;           k == any_result ==>
;           (forall (pure_result: Prims.unit).
;               (n % k + m % k) % k == (n + m) % k ==>
;               (k > 0 ==> k <> 0) /\
;               (forall (any_result: Prims.pos).
;                   k == any_result ==>
;                   (forall (any_result: Prims.int).
;                       m % k == any_result ==>
;                       m % k >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == m % k ==>
;                           m % k == return_val ==>
;                           (k > 0 ==> k >= 0 /\ k > 0) /\
;                           (forall (any_result: Prims.pos).
;                               k == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   (n % k + m % k % k) % k == (n + m % k) % k ==>
;                                   (k > 0 ==> k >= 0 /\ k > 0) /\
;                                   (forall (any_result: Prims.pos).
;                                       k == any_result ==>
;                                       (forall (pure_result: Prims.unit).
;                                           m % k % k == m % k ==> p pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_mod_then_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1105,2-1107,16); use=FStar.UInt128.fst(1105,2-1107,16)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1105,2-1107,16)
            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1104,18-1104,19)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1105,2-1107,16)
             (not (= @x2 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1105,2-1107,16)
               (= @x2 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1105,2-1107,16)
                  (= (Prims.op_Modulus @x1 @x2) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.int)
                     ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1105,2-1107,16)
                     (= (Prims.op_Addition @x0 (Prims.op_Modulus @x1 @x2)) @x6))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1105,2-1107,16)
                      (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1104,23-1104,24)
                      (or
                       label_2
                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1105,2-1107,16)
                       (not (= @x2 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.pos)
                         ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1105,2-1107,16)
                         (= @x2 @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.int)
                            ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1105,2-1107,16)
                            (=
                             (Prims.op_Modulus
                              (Prims.op_Addition @x0 (Prims.op_Modulus @x1 @x2))
                              @x2)
                             @x8)
                            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1105,2-1107,16)
                            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1104,38-1104,39)
                           (or
                            label_3
                            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1105,2-1107,16)
                            (not (= @x2 (BoxInt 0)))))
                          :qid @query.6)))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1105,2-1107,16)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 Prims.unit))
               ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1105,2-1107,16)
               (or
                label_5
                ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1105,2-1107,16)
                (=
                 (Prims.op_Modulus (Prims.op_Addition @x0 (Prims.op_Modulus @x1 @x2)) @x2)
                 (Prims.op_Modulus (Prims.op_Addition @x0 @x1) @x2))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1105,2-1107,16)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1105,2-1107,16)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1105,2-1107,16)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1105,2-1107,16)
                (ApplyTT @x3 @x4)))
             :qid @query.8)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1105,14-1105,15)
            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1105,14-1105,15)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1105,14-1105,15)
             (or
              label_6
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1105,14-1105,15)
              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1105,14-1105,15)
             (or
              label_7
              ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1105,14-1105,15)
              (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.UInt128.fst(229,33-1103,33); use=FStar.UInt128.fst(1105,2-1107,16)
               (= @x2 @x4))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1105,2-1105,9)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  ;; def=FStar.UInt128.fst(230,8-230,48); use=FStar.UInt128.fst(1105,2-1105,9)
                  (=
                   (Prims.op_Modulus
                    (Prims.op_Addition (Prims.op_Modulus @x0 @x2) (Prims.op_Modulus @x1 @x2))
                    @x2)
                   (Prims.op_Modulus (Prims.op_Addition @x0 @x1) @x2)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1106,17-1106,18)
                   (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1106,17-1106,18)
                   (or
                    label_8
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1106,17-1106,18)
                    (not (= @x2 (BoxInt 0)))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.pos)
                      ;; def=FStar.UInt128.fst(1105,2-1107,16); use=FStar.UInt128.fst(1105,2-1107,16)
                      (= @x2 @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.int)
                         ;; def=FStar.UInt128.fst(229,26-1106,19); use=FStar.UInt128.fst(1106,2-1106,19)
                         (= (Prims.op_Modulus @x1 @x2) @x7))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1106,12-1106,19)
                         (or
                          label_9
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1106,12-1106,19)
                          (>= (BoxInt_proj_0 (Prims.op_Modulus @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1105,2-1107,16)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.nat)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1105,2-1107,16)
                             (= @x8 (Prims.op_Modulus @x1 @x2))
                             ;; def=FStar.UInt128.fst(229,23-1106,19); use=FStar.UInt128.fst(1105,2-1107,16)
                             (= (Prims.op_Modulus @x1 @x2) @x8))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
                            (and
                             (implies
                              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1106,20-1106,21)
                              (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1106,20-1106,21)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1106,20-1106,21)
                               (or
                                label_10
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1106,20-1106,21)
                                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1106,20-1106,21)
                               (or
                                label_11
                                ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1106,20-1106,21)
                                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.pos)
                                 ;; def=FStar.UInt128.fst(229,33-1103,33); use=FStar.UInt128.fst(1105,2-1107,16)
                                 (= @x2 @x9))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1106,2-1106,9)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType @x10 Prims.unit)
                                    ;; def=FStar.UInt128.fst(230,8-230,48); use=FStar.UInt128.fst(1106,2-1106,9)
                                    (=
                                     (Prims.op_Modulus
                                      (Prims.op_Addition
                                       (Prims.op_Modulus @x0 @x2)
                                       (Prims.op_Modulus (Prims.op_Modulus @x1 @x2) @x2))
                                      @x2)
                                     (Prims.op_Modulus
                                      (Prims.op_Addition @x0 (Prims.op_Modulus @x1 @x2))
                                      @x2)))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1105,2-1107,16)
                                   (and
                                    (implies
                                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1107,15-1107,16)
                                     (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                     ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(1107,15-1107,16)
                                     (and
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1107,15-1107,16)
                                      (or
                                       label_12
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1107,15-1107,16)
                                       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                      ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(1107,15-1107,16)
                                      (or
                                       label_13
                                       ;; def=FStar.UInt128.fst(498,31-498,34); use=FStar.UInt128.fst(1107,15-1107,16)
                                       (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1105,2-1107,16)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.pos)
                                        ;; def=FStar.UInt128.fst(498,25-1103,33); use=FStar.UInt128.fst(1105,2-1107,16)
                                        (= @x2 @x11))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1107,2-1107,12)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Prims.unit)
                                           ;; def=FStar.UInt128.fst(499,10-499,30); use=FStar.UInt128.fst(1107,2-1107,12)
                                           (=
                                            (Prims.op_Modulus (Prims.op_Modulus @x1 @x2) @x2)
                                            (Prims.op_Modulus @x1 @x2)))
                                          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1107,2-1107,12)
                                          (Valid
                                           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1107,2-1107,12)
                                           (ApplyTT @x3 @x12)))
                                         :qid @query.17)))
                                      :qid @query.16))))
                                  :qid @query.15)))
                               :qid @query.14))))
                           :qid @query.13))))
                       :qid @query.12)))
                    :qid @query.11))))
                :qid @query.10)))
             :qid @query.9))))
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

; QUERY ID: (FStar.UInt128.add_mod_then_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_54b601985451a2432a353b711858af42 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_54b601985451a2432a353b711858af42 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_54b601985451a2432a353b711858af42))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(1109,22-1109,42); use=FStar.UInt128.fst(1109,22-1109,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_54b601985451a2432a353b711858af42)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(1109,29-1109,40); use=FStar.UInt128.fst(1109,29-1109,40)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_54b601985451a2432a353b711858af42))
    :qid refinement_interpretation_Tm_refine_54b601985451a2432a353b711858af42))
  :named refinement_interpretation_Tm_refine_54b601985451a2432a353b711858af42))
; haseq for Tm_refine_54b601985451a2432a353b711858af42
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_54b601985451a2432a353b711858af42))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_54b601985451a2432a353b711858af42))

; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat{m < Prims.pow2 32}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;       (forall (return_val: Prims.nonzero).
;           return_val == Prims.pow2 64 ==>
;           (forall (any_result: Prims.int).
;               n * Prims.pow2 32 % Prims.pow2 64 == any_result ==>
;               (forall (any_result: Prims.int).
;                   n * Prims.pow2 32 % Prims.pow2 64 + m == any_result ==>
;                   Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0)))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           n * Prims.pow2 32 % Prims.pow2 64 + m == (n * Prims.pow2 32 + m) % Prims.pow2 64 ==>
;           p pure_result) ==>
;       n * Prims.pow2 32 >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == n * Prims.pow2 32 ==>
;           m + n * Prims.pow2 32 % Prims.pow2 64 < Prims.pow2 64 /\
;           (forall (pure_result: Prims.unit).
;               m + n * Prims.pow2 32 % Prims.pow2 64 == (m + n * Prims.pow2 32) % Prims.pow2 64 ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_add’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Tm_refine_54b601985451a2432a353b711858af42))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1111,2-1111,40); use=FStar.UInt128.fst(1111,2-1111,40)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1111,2-1111,40)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1111,2-1111,40)
            (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1110,23-1110,30)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1111,2-1111,40)
             (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1111,2-1111,40)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.nonzero)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1111,2-1111,40)
               (= @x3 (Prims.pow2 (BoxInt 64))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1111,2-1111,40)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.int)
                  ;; def=FStar.UInt128.fst(1110,8-1110,66); use=FStar.UInt128.fst(1111,2-1111,40)
                  (=
                   (Prims.op_Modulus
                    (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32)))
                    (Prims.pow2 (BoxInt 64)))
                   @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1111,2-1111,40)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.int)
                     ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1111,2-1111,40)
                     (=
                      (Prims.op_Addition
                       (Prims.op_Modulus
                        (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32)))
                        (Prims.pow2 (BoxInt 64)))
                       @x1)
                      @x5)
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1111,2-1111,40)
                     (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1110,58-1110,65)
                    (or
                     label_2
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1111,2-1111,40)
                     (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1111,2-1111,40)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(1110,8-1110,66); use=FStar.UInt128.fst(1111,2-1111,40)
               (or
                label_4
                ;; def=FStar.UInt128.fst(1110,8-1110,66); use=FStar.UInt128.fst(1111,2-1111,40)
                (=
                 (Prims.op_Addition
                  (Prims.op_Modulus
                   (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32)))
                   (Prims.pow2 (BoxInt 64)))
                  @x1)
                 (Prims.op_Modulus
                  (Prims.op_Addition (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32))) @x1)
                  (Prims.pow2 (BoxInt 64))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1111,2-1111,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1111,2-1111,40)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1111,2-1111,40)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1111,2-1111,40)
                (ApplyTT @x2 @x3)))
             :qid @query.6)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1111,2-1111,40)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1111,19-1111,30)
           (or
            label_5
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1111,19-1111,30)
            (>=
             (BoxInt_proj_0 (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32))))
             (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1111,2-1111,40)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1111,2-1111,40)
               (= @x3 (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32)))))
              ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1111,2-1111,16)
              (and
               ;; def=FStar.UInt128.fst(627,18-627,33); use=FStar.UInt128.fst(1111,2-1111,16)
               (or
                label_6
                ;; def=FStar.UInt128.fst(627,18-627,33); use=FStar.UInt128.fst(1111,2-1111,16)
                (<
                 (BoxInt_proj_0
                  (Prims.op_Addition
                   @x1
                   (Prims.op_Modulus
                    (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32)))
                    (Prims.pow2 (BoxInt 64)))))
                 (BoxInt_proj_0 (Prims.pow2 (BoxInt 64)))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1111,2-1111,16)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.unit)
                   ;; def=FStar.UInt128.fst(628,17-628,43); use=FStar.UInt128.fst(1111,2-1111,16)
                   (=
                    (Prims.op_Addition
                     @x1
                     (Prims.op_Modulus
                      (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32)))
                      (Prims.pow2 (BoxInt 64))))
                    (Prims.op_Modulus
                     (Prims.op_Addition @x1 (Prims.op_Star @x0 (Prims.pow2 (BoxInt 32))))
                     (Prims.pow2 (BoxInt 64)))))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1111,2-1111,16)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1111,2-1111,16)
                   (ApplyTT @x2 @x4)))
                 :qid @query.8))))
             :qid @query.7))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.shift_add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.mul_wide_low (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.UInt128.mul_wide_low
;;; Fact-ids: Name FStar.UInt128.mul_wide_low; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1008,4-1008,16); use=FStar.UInt128.fst(1008,4-1008,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.mul_wide_low @x0 @x1)
     (Prims.op_Addition
      (Prims.op_Modulus
       (Prims.op_Star
        (Prims.op_Addition
         (FStar.UInt128.plh @x0 @x1)
         (Prims.op_Modulus
          (Prims.op_Addition (FStar.UInt128.phl @x0 @x1) (FStar.UInt128.pll_h @x0 @x1))
          (Prims.pow2 (BoxInt 32))))
        (Prims.pow2 (BoxInt 32)))
       (Prims.pow2 (BoxInt 64)))
      (FStar.UInt128.pll_l @x0 @x1)))
    :pattern ((FStar.UInt128.mul_wide_low @x0 @x1))
    :qid equation_FStar.UInt128.mul_wide_low))
  :named equation_FStar.UInt128.mul_wide_low))
; free var typing
;;; Fact-ids: Name FStar.UInt128.mul_wide_low; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1008,4-1008,16); use=FStar.UInt128.fst(1008,4-1008,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.mul_wide_low @x0 @x1) Prims.int))
    :pattern ((FStar.UInt128.mul_wide_low @x0 @x1))
    :qid typing_FStar.UInt128.mul_wide_low))
  :named typing_FStar.UInt128.mul_wide_low))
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
(push) ;; push{1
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

(declare-fun Tm_refine_54b601985451a2432a353b711858af42 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_54b601985451a2432a353b711858af42 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_54b601985451a2432a353b711858af42))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(1109,22-1109,42); use=FStar.UInt128.fst(1122,2-1122,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_54b601985451a2432a353b711858af42)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(1109,29-1109,40); use=FStar.UInt128.fst(1122,2-1122,11)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_54b601985451a2432a353b711858af42))
    :qid refinement_interpretation_Tm_refine_54b601985451a2432a353b711858af42))
  :named refinement_interpretation_Tm_refine_54b601985451a2432a353b711858af42))
; haseq for Tm_refine_54b601985451a2432a353b711858af42
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_54b601985451a2432a353b711858af42))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_54b601985451a2432a353b711858af42))
; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.UInt128.mul_wide_low x y == FStar.UInt64.v x * FStar.UInt64.v y % Prims.pow2 64 ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           Prims.pow2 32 * Prims.pow2 32 = Prims.pow2 64 ==>
;           (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;           (forall (return_val: Prims.nonzero).
;               return_val == Prims.pow2 32 ==>
;               (forall (any_result: Prims.int).
;                   (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32 == any_result ==>
;                   (forall (any_result: Prims.int).
;                       FStar.UInt128.plh x y +
;                       (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32 ==
;                       any_result ==>
;                       FStar.UInt128.plh x y +
;                       (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32 >=
;                       0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val ==
;                           FStar.UInt128.plh x y +
;                           (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32 ==>
;                           FStar.UInt128.plh x y +
;                           (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32 ==
;                           return_val ==>
;                           (forall (pure_result: Prims.unit).
;                               (FStar.UInt128.plh x y +
;                                 (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32) %
;                               Prims.pow2 32 *
;                               Prims.pow2 32 ==
;                               (FStar.UInt128.plh x y +
;                                 (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32) *
;                               Prims.pow2 32 %
;                               (Prims.pow2 32 * Prims.pow2 32) ==>
;                               (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;                               (forall (return_val: Prims.nonzero).
;                                   return_val == Prims.pow2 32 ==>
;                                   (forall (any_result: Prims.int).
;                                       (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) %
;                                       Prims.pow2 32 ==
;                                       any_result ==>
;                                       (forall (any_result: Prims.int).
;                                           FStar.UInt128.plh x y +
;                                           (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) %
;                                           Prims.pow2 32 ==
;                                           any_result ==>
;                                           (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;                                           (forall (return_val: Prims.nonzero).
;                                               return_val == Prims.pow2 32 ==>
;                                               (forall (any_result: Prims.int).
;                                                   (FStar.UInt128.plh x y +
;                                                     (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y
;                                                     ) %
;                                                     Prims.pow2 32) %
;                                                   Prims.pow2 32 ==
;                                                   any_result ==>
;                                                   (forall (any_result: Prims.int).
;                                                       (FStar.UInt128.plh x y +
;                                                         (FStar.UInt128.phl x y +
;                                                           FStar.UInt128.pll_h x y) %
;                                                         Prims.pow2 32) %
;                                                       Prims.pow2 32 *
;                                                       Prims.pow2 32 ==
;                                                       any_result ==>
;                                                       (forall (any_result: Prims.int).
;                                                           (FStar.UInt128.plh x y +
;                                                             (FStar.UInt128.phl x y +
;                                                               FStar.UInt128.pll_h x y) %
;                                                             Prims.pow2 32) %
;                                                           Prims.pow2 32 *
;                                                           Prims.pow2 32 +
;                                                           FStar.UInt128.pll_l x y ==
;                                                           any_result ==>
;                                                           (forall (any_result: Prims.prop).
;                                                               FStar.UInt128.mul_wide_low x y ==
;                                                               (FStar.UInt128.plh x y +
;                                                                 (FStar.UInt128.phl x y +
;                                                                   FStar.UInt128.pll_h x y) %
;                                                                 Prims.pow2 32) %
;                                                               Prims.pow2 32 *
;                                                               Prims.pow2 32 +
;                                                               FStar.UInt128.pll_l x y ==
;                                                               any_result ==>
;                                                               FStar.UInt128.mul_wide_low x y ==
;                                                               (FStar.UInt128.plh x y +
;                                                                 (FStar.UInt128.phl x y +
;                                                                   FStar.UInt128.pll_h x y) %
;                                                                 Prims.pow2 32) %
;                                                               Prims.pow2 32 *
;                                                               Prims.pow2 32 +
;                                                               FStar.UInt128.pll_l x y /\
;                                                               (forall (pure_result: Prims.unit).
;                                                                   FStar.UInt128.mul_wide_low x y ==
;                                                                   (FStar.UInt128.plh x y +
;                                                                     (FStar.UInt128.phl x y +
;                                                                       FStar.UInt128.pll_h x y) %
;                                                                     Prims.pow2 32) %
;                                                                   Prims.pow2 32 *
;                                                                   Prims.pow2 32 +
;                                                                   FStar.UInt128.pll_l x y ==>
;                                                                   (FStar.UInt.size (FStar.UInt128.plh
;                                                                           x
;                                                                           y)
;                                                                       64 /\
;                                                                     FStar.UInt128.plh x y <
;                                                                     Prims.pow2 64 - Prims.pow2 32 -
;                                                                     1 ==>
;                                                                     FStar.UInt128.plh x y >= 0) /\
;                                                                   (forall (return_val: Prims.nat).
;                                                                       return_val ==
;                                                                       FStar.UInt128.plh x y ==>
;                                                                       FStar.UInt128.phl x y +
;                                                                       FStar.UInt128.pll_h x y >=
;                                                                       0 /\
;                                                                       (forall (return_val:
;                                                                           Prims.nat).
;                                                                           return_val ==
;                                                                           FStar.UInt128.phl x y +
;                                                                           FStar.UInt128.pll_h x y ==>
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               (FStar.UInt128.plh x y +
;                                                                                 (FStar.UInt128.phl x
;                                                                                     y +
;                                                                                   FStar.UInt128.pll_h
;                                                                                     x
;                                                                                     y) %
;                                                                                 Prims.pow2 32) %
;                                                                               Prims.pow2 32 ==
;                                                                               (FStar.UInt128.plh x y +
;                                                                                 (FStar.UInt128.phl x
;                                                                                   y +
;                                                                                 FStar.UInt128.pll_h x
;                                                                                   y)) %
;                                                                               Prims.pow2 32 ==>
;                                                                               (Prims.pow2 32 > 0 ==>
;                                                                                 Prims.pow2 32 <> 0) /\
;                                                                               (forall (return_val:
;                                                                                   Prims.nonzero).
;                                                                                   return_val ==
;                                                                                   Prims.pow2 32 ==>
;                                                                                   (forall (any_result:
;                                                                                       Prims.int).
;                                                                                       (FStar.UInt128.plh
;                                                                                           x
;                                                                                           y +
;                                                                                         FStar.UInt128.phl
;                                                                                           x
;                                                                                           y +
;                                                                                         FStar.UInt128.pll_h
;                                                                                           x
;                                                                                           y) %
;                                                                                       Prims.pow2 32 ==
;                                                                                       any_result ==>
;                                                                                       (forall (any_result:
;                                                                                           Prims.int)
;                                                                                         .
;                                                                                           (FStar.UInt128.plh
;                                                                                               x
;                                                                                               y +
;                                                                                             FStar.UInt128.phl
;                                                                                               x
;                                                                                               y +
;                                                                                             FStar.UInt128.pll_h
;                                                                                               x
;                                                                                               y) %
;                                                                                           Prims.pow2
;                                                                                             32 *
;                                                                                           Prims.pow2
;                                                                                             32 ==
;                                                                                           any_result ==>
;                                                                                           (forall (any_result:
;                                                                                               Prims.int)
;                                                                                             .
;                                                                                               (FStar.UInt128.plh
;                                                                                                   x
;                                                                                                   y +
;                                                                                                 FStar.UInt128.phl
;                                                                                                   x
;                                                                                                   y +
;                                                                                                 FStar.UInt128.pll_h
;                                                                                                   x
;                                                                                                   y) %
;                                                                                               Prims.pow2
;                                                                                                 32 *
;                                                                                               Prims.pow2
;                                                                                                 32 +
;                                                                                               FStar.UInt128.pll_l
;                                                                                                 x
;                                                                                                 y ==
;                                                                                               any_result ==>
;                                                                                               (forall
;                                                                                                   (any_result:
;                                                                                                   Prims.prop)
;                                                                                                 .
;                                                                                                   FStar.UInt128.mul_wide_low
;                                                                                                     x
;                                                                                                     y
;                                                                                                    ==
;                                                                                                   (FStar.UInt128.plh
;                                                                                                       x
;                                                                                                       y
;                                                                                                      +
;                                                                                                     FStar.UInt128.phl
;                                                                                                       x
;                                                                                                       y
;                                                                                                      +
;                                                                                                     FStar.UInt128.pll_h
;                                                                                                       x
;                                                                                                       y
; 
;                                                                                                   ) %
;                                                                                                   Prims.pow2
;                                                                                                     32
;                                                                                                    *
;                                                                                                   Prims.pow2
;                                                                                                     32
;                                                                                                    +
;                                                                                                   FStar.UInt128.pll_l
;                                                                                                     x
;                                                                                                     y
;                                                                                                    ==
;                                                                                                   any_result ==>
;                                                                                                   FStar.UInt128.mul_wide_low
;                                                                                                     x
;                                                                                                     y
;                                                                                                    ==
;                                                                                                   (FStar.UInt128.plh
;                                                                                                       x
;                                                                                                       y
;                                                                                                      +
;                                                                                                     FStar.UInt128.phl
;                                                                                                       x
;                                                                                                       y
;                                                                                                      +
;                                                                                                     FStar.UInt128.pll_h
;                                                                                                       x
;                                                                                                       y
; 
;                                                                                                   ) %
;                                                                                                   Prims.pow2
;                                                                                                     32
;                                                                                                    *
;                                                                                                   Prims.pow2
;                                                                                                     32
;                                                                                                    +
;                                                                                                   FStar.UInt128.pll_l
;                                                                                                     x
;                                                                                                     y
;                                                                                                    /\
;                                                                                                   (forall
;                                                                                                       (pure_result:
;                                                                                                       Prims.unit)
;                                                                                                     .
;                                                                                                       FStar.UInt128.mul_wide_low
;                                                                                                         x
;                                                                                                         y
;                                                                                                        ==
;                                                                                                       (
;                                                                                                         FStar.UInt128.plh
;                                                                                                           x
;                                                                                                           y
;                                                                                                          +
;                                                                                                         FStar.UInt128.phl
;                                                                                                           x
;                                                                                                           y
;                                                                                                          +
;                                                                                                         FStar.UInt128.pll_h
;                                                                                                           x
;                                                                                                           y
; 
;                                                                                                       ) %
;                                                                                                       Prims.pow2
;                                                                                                         32
;                                                                                                        *
;                                                                                                       Prims.pow2
;                                                                                                         32
;                                                                                                        +
;                                                                                                       FStar.UInt128.pll_l
;                                                                                                         x
;                                                                                                         y
;                                                                                                        ==>
;                                                                                                       FStar.UInt128.plh
;                                                                                                         x
;                                                                                                         y
;                                                                                                        +
;                                                                                                       FStar.UInt128.phl
;                                                                                                         x
;                                                                                                         y
;                                                                                                        +
;                                                                                                       FStar.UInt128.pll_h
;                                                                                                         x
;                                                                                                         y
;                                                                                                        >=
;                                                                                                       0 /\
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (return_val:
;                                                                                                           Prims.nat)
;                                                                                                         .
;                                                                                                           return_val ==
;                                                                                                           FStar.UInt128.plh
;                                                                                                             x
;                                                                                                             y
;                                                                                                            +
;                                                                                                           FStar.UInt128.phl
;                                                                                                             x
;                                                                                                             y
;                                                                                                            +
;                                                                                                           FStar.UInt128.pll_h
;                                                                                                             x
;                                                                                                             y
;                                                                                                            ==>
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (pure_result:
;                                                                                                               Prims.unit)
;                                                                                                             .
;                                                                                                               (
;                                                                                                                 FStar.UInt128.plh
;                                                                                                                   x
;                                                                                                                   y
;                                                                                                                  +
;                                                                                                                 FStar.UInt128.phl
;                                                                                                                   x
;                                                                                                                   y
;                                                                                                                  +
;                                                                                                                 FStar.UInt128.pll_h
;                                                                                                                   x
;                                                                                                                   y
; 
;                                                                                                               ) %
;                                                                                                               Prims.pow2
;                                                                                                                 32
;                                                                                                                *
;                                                                                                               Prims.pow2
;                                                                                                                 32
;                                                                                                                ==
;                                                                                                               (
;                                                                                                                 FStar.UInt128.plh
;                                                                                                                   x
;                                                                                                                   y
;                                                                                                                  +
;                                                                                                                 FStar.UInt128.phl
;                                                                                                                   x
;                                                                                                                   y
;                                                                                                                  +
;                                                                                                                 FStar.UInt128.pll_h
;                                                                                                                   x
;                                                                                                                   y
; 
;                                                                                                               ) *
;                                                                                                               Prims.pow2
;                                                                                                                 32
;                                                                                                                %
;                                                                                                               (Prims.pow2
;                                                                                                                 32
;                                                                                                                *
;                                                                                                               Prims.pow2
;                                                                                                                 32
;                                                                                                               ) ==>
;                                                                                                               FStar.UInt128.plh
;                                                                                                                 x
;                                                                                                                 y
;                                                                                                                +
;                                                                                                               FStar.UInt128.phl
;                                                                                                                 x
;                                                                                                                 y
;                                                                                                                +
;                                                                                                               FStar.UInt128.pll_h
;                                                                                                                 x
;                                                                                                                 y
;                                                                                                                >=
;                                                                                                               0 /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (return_val:
;                                                                                                                   Prims.nat)
;                                                                                                                 .
;                                                                                                                   return_val ==
;                                                                                                                   FStar.UInt128.plh
;                                                                                                                     x
;                                                                                                                     y
;                                                                                                                    +
;                                                                                                                   FStar.UInt128.phl
;                                                                                                                     x
;                                                                                                                     y
;                                                                                                                    +
;                                                                                                                   FStar.UInt128.pll_h
;                                                                                                                     x
;                                                                                                                     y
;                                                                                                                    ==>
;                                                                                                                   (
;                                                                                                                     FStar.UInt.size
;                                                                                                                       (
;                                                                                                                         FStar.UInt128.pll_l
;                                                                                                                           x
;                                                                                                                           y
; 
;                                                                                                                       )
;                                                                                                                       32
;                                                                                                                      ==>
;                                                                                                                     FStar.UInt128.pll_l
;                                                                                                                       x
;                                                                                                                       y
;                                                                                                                      >=
;                                                                                                                     0 /\
;                                                                                                                     FStar.UInt128.pll_l
;                                                                                                                       x
;                                                                                                                       y
;                                                                                                                      <
;                                                                                                                     Prims.pow2
;                                                                                                                       32
; 
;                                                                                                                   ) /\
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (return_val:
;                                                                                                                       m:
;                                                                                                                       Prims.nat
;                                                                                                                         {
;                                                                                                                           m <
;                                                                                                                           Prims.pow2
;                                                                                                                             32
; 
;                                                                                                                         })
;                                                                                                                     .
;                                                                                                                       return_val ==
;                                                                                                                       FStar.UInt128.pll_l
;                                                                                                                         x
;                                                                                                                         y
;                                                                                                                        ==>
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (pure_result:
;                                                                                                                           Prims.unit)
;                                                                                                                         .
;                                                                                                                           (
;                                                                                                                             FStar.UInt128.plh
;                                                                                                                               x
;                                                                                                                               y
;                                                                                                                              +
;                                                                                                                             FStar.UInt128.phl
;                                                                                                                               x
;                                                                                                                               y
;                                                                                                                              +
;                                                                                                                             FStar.UInt128.pll_h
;                                                                                                                               x
;                                                                                                                               y
; 
;                                                                                                                           ) *
;                                                                                                                           Prims.pow2
;                                                                                                                             32
;                                                                                                                            %
;                                                                                                                           Prims.pow2
;                                                                                                                             64
;                                                                                                                            +
;                                                                                                                           FStar.UInt128.pll_l
;                                                                                                                             x
;                                                                                                                             y
;                                                                                                                            ==
;                                                                                                                           (
;                                                                                                                             (
;                                                                                                                               FStar.UInt128.plh
;                                                                                                                                 x
;                                                                                                                                 y
;                                                                                                                                +
;                                                                                                                               FStar.UInt128.phl
;                                                                                                                                 x
;                                                                                                                                 y
;                                                                                                                                +
;                                                                                                                               FStar.UInt128.pll_h
;                                                                                                                                 x
;                                                                                                                                 y
; 
;                                                                                                                             ) *
;                                                                                                                             Prims.pow2
;                                                                                                                               32
;                                                                                                                              +
;                                                                                                                             FStar.UInt128.pll_l
;                                                                                                                               x
;                                                                                                                               y
; 
;                                                                                                                           ) %
;                                                                                                                           Prims.pow2
;                                                                                                                             64
;                                                                                                                            ==>
;                                                                                                                           (
;                                                                                                                             Prims.pow2
;                                                                                                                               64
;                                                                                                                              >
;                                                                                                                             0 ==>
;                                                                                                                             Prims.pow2
;                                                                                                                               64
;                                                                                                                              <>
;                                                                                                                             0
;                                                                                                                           ) /\
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (return_val:
;                                                                                                                               Prims.nonzero)
;                                                                                                                             .
;                                                                                                                               return_val ==
;                                                                                                                               Prims.pow2
;                                                                                                                                 64
;                                                                                                                                ==>
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (any_result:
;                                                                                                                                   Prims.int)
;                                                                                                                                 .
;                                                                                                                                   (
;                                                                                                                                     (
;                                                                                                                                       FStar.UInt128.plh
;                                                                                                                                         x
;                                                                                                                                         y
;                                                                                                                                        +
;                                                                                                                                       FStar.UInt128.phl
;                                                                                                                                         x
;                                                                                                                                         y
;                                                                                                                                        +
;                                                                                                                                       FStar.UInt128.pll_h
;                                                                                                                                         x
;                                                                                                                                         y
; 
;                                                                                                                                     ) *
;                                                                                                                                     Prims.pow2
;                                                                                                                                       32
;                                                                                                                                      +
;                                                                                                                                     FStar.UInt128.pll_l
;                                                                                                                                       x
;                                                                                                                                       y
; 
;                                                                                                                                   ) %
;                                                                                                                                   Prims.pow2
;                                                                                                                                     64
;                                                                                                                                    ==
;                                                                                                                                   any_result ==>
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (any_result:
;                                                                                                                                       Prims.prop)
;                                                                                                                                     .
;                                                                                                                                       FStar.UInt128.mul_wide_low
;                                                                                                                                         x
;                                                                                                                                         y
;                                                                                                                                        ==
;                                                                                                                                       (
;                                                                                                                                         (
;                                                                                                                                           FStar.UInt128.plh
;                                                                                                                                             x
;                                                                                                                                             y
;                                                                                                                                            +
;                                                                                                                                           FStar.UInt128.phl
;                                                                                                                                             x
;                                                                                                                                             y
;                                                                                                                                            +
;                                                                                                                                           FStar.UInt128.pll_h
;                                                                                                                                             x
;                                                                                                                                             y
; 
;                                                                                                                                         ) *
;                                                                                                                                         Prims.pow2
;                                                                                                                                           32
;                                                                                                                                          +
;                                                                                                                                         FStar.UInt128.pll_l
;                                                                                                                                           x
;                                                                                                                                           y
; 
;                                                                                                                                       ) %
;                                                                                                                                       Prims.pow2
;                                                                                                                                         64
;                                                                                                                                        ==
;                                                                                                                                       any_result ==>
;                                                                                                                                       FStar.UInt128.mul_wide_low
;                                                                                                                                         x
;                                                                                                                                         y
;                                                                                                                                        ==
;                                                                                                                                       (
;                                                                                                                                         (
;                                                                                                                                           FStar.UInt128.plh
;                                                                                                                                             x
;                                                                                                                                             y
;                                                                                                                                            +
;                                                                                                                                           FStar.UInt128.phl
;                                                                                                                                             x
;                                                                                                                                             y
;                                                                                                                                            +
;                                                                                                                                           FStar.UInt128.pll_h
;                                                                                                                                             x
;                                                                                                                                             y
; 
;                                                                                                                                         ) *
;                                                                                                                                         Prims.pow2
;                                                                                                                                           32
;                                                                                                                                          +
;                                                                                                                                         FStar.UInt128.pll_l
;                                                                                                                                           x
;                                                                                                                                           y
; 
;                                                                                                                                       ) %
;                                                                                                                                       Prims.pow2
;                                                                                                                                         64
;                                                                                                                                        /\
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (pure_result:
;                                                                                                                                           Prims.unit)
;                                                                                                                                         .
;                                                                                                                                           FStar.UInt128.mul_wide_low
;                                                                                                                                             x
;                                                                                                                                             y
;                                                                                                                                            ==
;                                                                                                                                           (
;                                                                                                                                             (
;                                                                                                                                               FStar.UInt128.plh
;                                                                                                                                                 x
;                                                                                                                                                 y
;                                                                                                                                                +
;                                                                                                                                               FStar.UInt128.phl
;                                                                                                                                                 x
;                                                                                                                                                 y
;                                                                                                                                                +
;                                                                                                                                               FStar.UInt128.pll_h
;                                                                                                                                                 x
;                                                                                                                                                 y
; 
;                                                                                                                                             ) *
;                                                                                                                                             Prims.pow2
;                                                                                                                                               32
;                                                                                                                                              +
;                                                                                                                                             FStar.UInt128.pll_l
;                                                                                                                                               x
;                                                                                                                                               y
; 
;                                                                                                                                           ) %
;                                                                                                                                           Prims.pow2
;                                                                                                                                             64
;                                                                                                                                            ==>
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (pure_result:
;                                                                                                                                               Prims.unit)
;                                                                                                                                             .
;                                                                                                                                               FStar.UInt64.v
;                                                                                                                                                 x
;                                                                                                                                                *
;                                                                                                                                               FStar.UInt64.v
;                                                                                                                                                 y
;                                                                                                                                                %
;                                                                                                                                               Prims.pow2
;                                                                                                                                                 64
;                                                                                                                                                ==
;                                                                                                                                               (
;                                                                                                                                                 (
;                                                                                                                                                   FStar.UInt128.plh
;                                                                                                                                                     x
;                                                                                                                                                     y
;                                                                                                                                                    +
;                                                                                                                                                   FStar.UInt128.phl
;                                                                                                                                                     x
;                                                                                                                                                     y
;                                                                                                                                                    +
;                                                                                                                                                   FStar.UInt128.pll_h
;                                                                                                                                                     x
;                                                                                                                                                     y
; 
;                                                                                                                                                 ) *
;                                                                                                                                                 Prims.pow2
;                                                                                                                                                   32
;                                                                                                                                                  +
;                                                                                                                                                 FStar.UInt128.pll_l
;                                                                                                                                                   x
;                                                                                                                                                   y
; 
;                                                                                                                                               ) %
;                                                                                                                                               Prims.pow2
;                                                                                                                                                 64
;                                                                                                                                                ==>
;                                                                                                                                               p
;                                                                                                                                                 pure_result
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
; While typechecking the top-level declaration ‘let mul_wide_low_ok’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1115,2-1124,24)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1114,51-1114,58)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1115,2-1124,24)
           (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1115,2-1124,24)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(1114,8-1114,59); use=FStar.UInt128.fst(1115,2-1124,24)
               (or
                label_3
                ;; def=FStar.UInt128.fst(1114,8-1114,59); use=FStar.UInt128.fst(1115,2-1124,24)
                (=
                 (FStar.UInt128.mul_wide_low @x0 @x1)
                 (Prims.op_Modulus
                  (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                  (Prims.pow2 (BoxInt 64))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1115,2-1124,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1115,2-1124,24)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1115,2-1124,24)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1115,2-1124,24)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1115,7-1115,16)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(1115,7-1115,16)
              (=
               (Prims.op_Star (Prims.pow2 (BoxInt 32)) (Prims.pow2 (BoxInt 32)))
               (Prims.pow2 (BoxInt 64))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1116,45-1116,52)
               (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1116,45-1116,52)
               (or
                label_4
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1116,45-1116,52)
                (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.nonzero)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                  (= @x4 (Prims.pow2 (BoxInt 32))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.int)
                     ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                     (=
                      (Prims.op_Modulus
                       (Prims.op_Addition (FStar.UInt128.phl @x0 @x1) (FStar.UInt128.pll_h @x0 @x1))
                       (Prims.pow2 (BoxInt 32)))
                      @x5))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.int)
                        ;; def=FStar.UInt128.fst(221,15-1116,53); use=FStar.UInt128.fst(1116,2-1116,53)
                        (=
                         (Prims.op_Addition
                          (FStar.UInt128.plh @x0 @x1)
                          (Prims.op_Modulus
                           (Prims.op_Addition
                            (FStar.UInt128.phl @x0 @x1)
                            (FStar.UInt128.pll_h @x0 @x1))
                           (Prims.pow2 (BoxInt 32))))
                         @x6))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                       (and
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1116,10-1116,53)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1116,10-1116,53)
                         (>=
                          (BoxInt_proj_0
                           (Prims.op_Addition
                            (FStar.UInt128.plh @x0 @x1)
                            (Prims.op_Modulus
                             (Prims.op_Addition
                              (FStar.UInt128.phl @x0 @x1)
                              (FStar.UInt128.pll_h @x0 @x1))
                             (Prims.pow2 (BoxInt 32)))))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.nat)
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                            (=
                             @x7
                             (Prims.op_Addition
                              (FStar.UInt128.plh @x0 @x1)
                              (Prims.op_Modulus
                               (Prims.op_Addition
                                (FStar.UInt128.phl @x0 @x1)
                                (FStar.UInt128.pll_h @x0 @x1))
                               (Prims.pow2 (BoxInt 32)))))
                            ;; def=FStar.UInt128.fst(221,13-1116,53); use=FStar.UInt128.fst(1115,2-1124,24)
                            (=
                             (Prims.op_Addition
                              (FStar.UInt128.plh @x0 @x1)
                              (Prims.op_Modulus
                               (Prims.op_Addition
                                (FStar.UInt128.phl @x0 @x1)
                                (FStar.UInt128.pll_h @x0 @x1))
                               (Prims.pow2 (BoxInt 32))))
                             @x7))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1116,2-1116,9)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Prims.unit)
                               ;; def=FStar.UInt128.fst(222,8-222,45); use=FStar.UInt128.fst(1116,2-1116,9)
                               (=
                                (Prims.op_Star
                                 (Prims.op_Modulus
                                  (Prims.op_Addition
                                   (FStar.UInt128.plh @x0 @x1)
                                   (Prims.op_Modulus
                                    (Prims.op_Addition
                                     (FStar.UInt128.phl @x0 @x1)
                                     (FStar.UInt128.pll_h @x0 @x1))
                                    (Prims.pow2 (BoxInt 32))))
                                  (Prims.pow2 (BoxInt 32)))
                                 (Prims.pow2 (BoxInt 32)))
                                (Prims.op_Modulus
                                 (Prims.op_Star
                                  (Prims.op_Addition
                                   (FStar.UInt128.plh @x0 @x1)
                                   (Prims.op_Modulus
                                    (Prims.op_Addition
                                     (FStar.UInt128.phl @x0 @x1)
                                     (FStar.UInt128.pll_h @x0 @x1))
                                    (Prims.pow2 (BoxInt 32))))
                                  (Prims.pow2 (BoxInt 32)))
                                 (Prims.op_Star (Prims.pow2 (BoxInt 32)) (Prims.pow2 (BoxInt 32))))))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                              (and
                               (implies
                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1118,45-1118,52)
                                (>
                                 (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))
                                 (BoxInt_proj_0 (BoxInt 0)))
                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1118,45-1118,52)
                                (or
                                 label_6
                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1118,45-1118,52)
                                 (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 Prims.nonzero)
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                   (= @x9 (Prims.pow2 (BoxInt 32))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (and
                                      (HasType @x10 Prims.int)
                                      ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                                      (=
                                       (Prims.op_Modulus
                                        (Prims.op_Addition
                                         (FStar.UInt128.phl @x0 @x1)
                                         (FStar.UInt128.pll_h @x0 @x1))
                                        (Prims.pow2 (BoxInt 32)))
                                       @x10))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 Prims.int)
                                         ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                                         (=
                                          (Prims.op_Addition
                                           (FStar.UInt128.plh @x0 @x1)
                                           (Prims.op_Modulus
                                            (Prims.op_Addition
                                             (FStar.UInt128.phl @x0 @x1)
                                             (FStar.UInt128.pll_h @x0 @x1))
                                            (Prims.pow2 (BoxInt 32))))
                                          @x11))
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                        (and
                                         (implies
                                          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1118,56-1118,63)
                                          (>
                                           (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))
                                           (BoxInt_proj_0 (BoxInt 0)))
                                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1118,56-1118,63)
                                          (or
                                           label_7
                                           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1118,56-1118,63)
                                           (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 Prims.nonzero)
                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                             (= @x12 (Prims.pow2 (BoxInt 32))))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (and
                                                (HasType @x13 Prims.int)
                                                ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                                                (=
                                                 (Prims.op_Modulus
                                                  (Prims.op_Addition
                                                   (FStar.UInt128.plh @x0 @x1)
                                                   (Prims.op_Modulus
                                                    (Prims.op_Addition
                                                     (FStar.UInt128.phl @x0 @x1)
                                                     (FStar.UInt128.pll_h @x0 @x1))
                                                    (Prims.pow2 (BoxInt 32))))
                                                  (Prims.pow2 (BoxInt 32)))
                                                 @x13))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x14 Prims.int)
                                                   ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                                                   (=
                                                    (Prims.op_Star
                                                     (Prims.op_Modulus
                                                      (Prims.op_Addition
                                                       (FStar.UInt128.plh @x0 @x1)
                                                       (Prims.op_Modulus
                                                        (Prims.op_Addition
                                                         (FStar.UInt128.phl @x0 @x1)
                                                         (FStar.UInt128.pll_h @x0 @x1))
                                                        (Prims.pow2 (BoxInt 32))))
                                                      (Prims.pow2 (BoxInt 32)))
                                                     (Prims.pow2 (BoxInt 32)))
                                                    @x14))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 Prims.int)
                                                      ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(1115,2-1124,24)
                                                      (=
                                                       (Prims.op_Addition
                                                        (Prims.op_Star
                                                         (Prims.op_Modulus
                                                          (Prims.op_Addition
                                                           (FStar.UInt128.plh @x0 @x1)
                                                           (Prims.op_Modulus
                                                            (Prims.op_Addition
                                                             (FStar.UInt128.phl @x0 @x1)
                                                             (FStar.UInt128.pll_h @x0 @x1))
                                                            (Prims.pow2 (BoxInt 32))))
                                                          (Prims.pow2 (BoxInt 32)))
                                                         (Prims.pow2 (BoxInt 32)))
                                                        (FStar.UInt128.pll_l @x0 @x1))
                                                       @x15))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.prop)
                                                         ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(1115,2-1124,24)
                                                         (=
                                                          (Prims.eq2
                                                           U_zero
                                                           Prims.int
                                                           (FStar.UInt128.mul_wide_low @x0 @x1)
                                                           (Prims.op_Addition
                                                            (Prims.op_Star
                                                             (Prims.op_Modulus
                                                              (Prims.op_Addition
                                                               (FStar.UInt128.plh @x0 @x1)
                                                               (Prims.op_Modulus
                                                                (Prims.op_Addition
                                                                 (FStar.UInt128.phl @x0 @x1)
                                                                 (FStar.UInt128.pll_h @x0 @x1))
                                                                (Prims.pow2 (BoxInt 32))))
                                                              (Prims.pow2 (BoxInt 32)))
                                                             (Prims.pow2 (BoxInt 32)))
                                                            (FStar.UInt128.pll_l @x0 @x1)))
                                                          @x16))
                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1117,2-1117,8)
                                                        (and
                                                         ;; def=FStar.UInt128.fst(1117,9-1118,86); use=FStar.UInt128.fst(1117,2-1117,8)
                                                         (or
                                                          label_8
                                                          ;; def=FStar.UInt128.fst(1117,9-1118,86); use=FStar.UInt128.fst(1117,2-1117,8)
                                                          (=
                                                           (FStar.UInt128.mul_wide_low @x0 @x1)
                                                           (Prims.op_Addition
                                                            (Prims.op_Star
                                                             (Prims.op_Modulus
                                                              (Prims.op_Addition
                                                               (FStar.UInt128.plh @x0 @x1)
                                                               (Prims.op_Modulus
                                                                (Prims.op_Addition
                                                                 (FStar.UInt128.phl @x0 @x1)
                                                                 (FStar.UInt128.pll_h @x0 @x1))
                                                                (Prims.pow2 (BoxInt 32))))
                                                              (Prims.pow2 (BoxInt 32)))
                                                             (Prims.pow2 (BoxInt 32)))
                                                            (FStar.UInt128.pll_l @x0 @x1))))
                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1117,2-1117,8)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x17 Prims.unit)
                                                             ;; def=FStar.UInt128.fst(1117,9-1118,86); use=FStar.UInt128.fst(1117,2-1117,8)
                                                             (=
                                                              (FStar.UInt128.mul_wide_low @x0 @x1)
                                                              (Prims.op_Addition
                                                               (Prims.op_Star
                                                                (Prims.op_Modulus
                                                                 (Prims.op_Addition
                                                                  (FStar.UInt128.plh @x0 @x1)
                                                                  (Prims.op_Modulus
                                                                   (Prims.op_Addition
                                                                    (FStar.UInt128.phl @x0 @x1)
                                                                    (FStar.UInt128.pll_h @x0 @x1))
                                                                   (Prims.pow2 (BoxInt 32))))
                                                                 (Prims.pow2 (BoxInt 32)))
                                                                (Prims.pow2 (BoxInt 32)))
                                                               (FStar.UInt128.pll_l @x0 @x1))))
                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                            (and
                                                             (implies
                                                              ;; def=FStar.UInt128.fst(996,40-996,65); use=FStar.UInt128.fst(1119,20-1119,23)
                                                              (and
                                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1119,19-1119,28)
                                                               (Valid
                                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1119,19-1119,28)
                                                                (FStar.UInt.size
                                                                 (FStar.UInt128.plh @x0 @x1)
                                                                 (BoxInt 64)))
                                                               ;; def=FStar.UInt128.fst(996,40-996,65); use=FStar.UInt128.fst(1119,19-1119,28)
                                                               (<
                                                                (BoxInt_proj_0
                                                                 (FStar.UInt128.plh @x0 @x1))
                                                                (BoxInt_proj_0
                                                                 (Prims.op_Subtraction
                                                                  (Prims.op_Subtraction
                                                                   (Prims.pow2 (BoxInt 64))
                                                                   (Prims.pow2 (BoxInt 32)))
                                                                  (BoxInt 1)))))
                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1119,19-1119,28)
                                                              (or
                                                               label_9
                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1119,19-1119,28)
                                                               (>=
                                                                (BoxInt_proj_0
                                                                 (FStar.UInt128.plh @x0 @x1))
                                                                (BoxInt_proj_0 (BoxInt 0)))))
                                                             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                             (forall ((@x18 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x18 Prims.nat)
                                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                 (= @x18 (FStar.UInt128.plh @x0 @x1)))
                                                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                (and
                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1119,29-1119,50)
                                                                 (or
                                                                  label_10
                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1119,29-1119,50)
                                                                  (>=
                                                                   (BoxInt_proj_0
                                                                    (Prims.op_Addition
                                                                     (FStar.UInt128.phl @x0 @x1)
                                                                     (FStar.UInt128.pll_h @x0 @x1)))
                                                                   (BoxInt_proj_0 (BoxInt 0))))
                                                                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                 (forall ((@x19 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x19 Prims.nat)
                                                                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                     (=
                                                                      @x19
                                                                      (Prims.op_Addition
                                                                       (FStar.UInt128.phl @x0 @x1)
                                                                       (FStar.UInt128.pll_h @x0 @x1))))
                                                                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1119,2-1119,18)
                                                                    (forall ((@x20 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x20 Prims.unit)
                                                                        ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1119,2-1119,18)
                                                                        (=
                                                                         (Prims.op_Modulus
                                                                          (Prims.op_Addition
                                                                           (FStar.UInt128.plh
                                                                            @x0
                                                                            @x1)
                                                                           (Prims.op_Modulus
                                                                            (Prims.op_Addition
                                                                             (FStar.UInt128.phl
                                                                              @x0
                                                                              @x1)
                                                                             (FStar.UInt128.pll_h
                                                                              @x0
                                                                              @x1))
                                                                            (Prims.pow2 (BoxInt 32))))
                                                                          (Prims.pow2 (BoxInt 32)))
                                                                         (Prims.op_Modulus
                                                                          (Prims.op_Addition
                                                                           (FStar.UInt128.plh
                                                                            @x0
                                                                            @x1)
                                                                           (Prims.op_Addition
                                                                            (FStar.UInt128.phl
                                                                             @x0
                                                                             @x1)
                                                                            (FStar.UInt128.pll_h
                                                                             @x0
                                                                             @x1)))
                                                                          (Prims.pow2 (BoxInt 32)))))
                                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                       (and
                                                                        (implies
                                                                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1120,64-1120,71)
                                                                         (>
                                                                          (BoxInt_proj_0
                                                                           (Prims.pow2 (BoxInt 32)))
                                                                          (BoxInt_proj_0 (BoxInt 0)))
                                                                         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1120,64-1120,71)
                                                                         (or
                                                                          label_11
                                                                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1120,64-1120,71)
                                                                          (not
                                                                           (=
                                                                            (Prims.pow2 (BoxInt 32))
                                                                            (BoxInt 0)))))
                                                                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                        (forall ((@x21 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x21
                                                                             Prims.nonzero)
                                                                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                            (=
                                                                             @x21
                                                                             (Prims.pow2 (BoxInt 32))))
                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                           (forall ((@x22 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x22
                                                                                Prims.int)
                                                                               ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                               (=
                                                                                (Prims.op_Modulus
                                                                                 (Prims.op_Addition
                                                                                  (Prims.op_Addition
                                                                                   (FStar.UInt128.plh
                                                                                    @x0
                                                                                    @x1)
                                                                                   (FStar.UInt128.phl
                                                                                    @x0
                                                                                    @x1))
                                                                                  (FStar.UInt128.pll_h
                                                                                   @x0
                                                                                   @x1))
                                                                                 (Prims.pow2
                                                                                  (BoxInt 32)))
                                                                                @x22))
                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                              (forall ((@x23 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x23
                                                                                   Prims.int)
                                                                                  ;; def=FStar.UInt128.fst(1115,2-1124,24); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                  (=
                                                                                   (Prims.op_Star
                                                                                    (Prims.op_Modulus
                                                                                     (Prims.op_Addition
                                                                                      (Prims.op_Addition
                                                                                       (FStar.UInt128.plh
                                                                                        @x0
                                                                                        @x1)
                                                                                       (FStar.UInt128.phl
                                                                                        @x0
                                                                                        @x1))
                                                                                      (FStar.UInt128.pll_h
                                                                                       @x0
                                                                                       @x1))
                                                                                     (Prims.pow2
                                                                                      (BoxInt 32)))
                                                                                    (Prims.pow2
                                                                                     (BoxInt 32)))
                                                                                   @x23))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                 (forall
                                                                                   ((@x24 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x24
                                                                                      Prims.int)
                                                                                     ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                     (=
                                                                                      (Prims.op_Addition
                                                                                       (Prims.op_Star
                                                                                        (Prims.op_Modulus
                                                                                         (Prims.op_Addition
                                                                                          (Prims.op_Addition
                                                                                           (FStar.UInt128.plh
                                                                                            @x0
                                                                                            @x1)
                                                                                           (FStar.UInt128.phl
                                                                                            @x0
                                                                                            @x1))
                                                                                          (FStar.UInt128.pll_h
                                                                                           @x0
                                                                                           @x1))
                                                                                         (Prims.pow2
                                                                                          (BoxInt 32)))
                                                                                        (Prims.pow2
                                                                                         (BoxInt 32)))
                                                                                       (FStar.UInt128.pll_l
                                                                                        @x0
                                                                                        @x1))
                                                                                      @x24))
                                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                    (forall
                                                                                      ((@x25 Term))
                                                                                     (! (implies
                                                                                       (and
                                                                                        (HasType
                                                                                         @x25
                                                                                         Prims.prop)
                                                                                        ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                        (=
                                                                                         (Prims.eq2
                                                                                          U_zero
                                                                                          Prims.int
                                                                                          (FStar.UInt128.mul_wide_low
                                                                                           @x0
                                                                                           @x1)
                                                                                          (Prims.op_Addition
                                                                                           (Prims.op_Star
                                                                                            (Prims.op_Modulus
                                                                                             (Prims.op_Addition
                                                                                              (Prims.op_Addition
                                                                                               (FStar.UInt128.plh
                                                                                                @x0
                                                                                                @x1)
                                                                                               (FStar.UInt128.phl
                                                                                                @x0
                                                                                                @x1))
                                                                                              (FStar.UInt128.pll_h
                                                                                               @x0
                                                                                               @x1))
                                                                                             (Prims.pow2
                                                                                              (BoxInt
                                                                                               32)))
                                                                                            (Prims.pow2
                                                                                             (BoxInt
                                                                                              32)))
                                                                                           (FStar.UInt128.pll_l
                                                                                            @x0
                                                                                            @x1)))
                                                                                         @x25))
                                                                                       ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1120,2-1120,8)
                                                                                       (and
                                                                                        ;; def=FStar.UInt128.fst(1120,9-1120,94); use=FStar.UInt128.fst(1120,2-1120,8)
                                                                                        (or
                                                                                         label_12
                                                                                         ;; def=FStar.UInt128.fst(1120,9-1120,94); use=FStar.UInt128.fst(1120,2-1120,8)
                                                                                         (=
                                                                                          (FStar.UInt128.mul_wide_low
                                                                                           @x0
                                                                                           @x1)
                                                                                          (Prims.op_Addition
                                                                                           (Prims.op_Star
                                                                                            (Prims.op_Modulus
                                                                                             (Prims.op_Addition
                                                                                              (Prims.op_Addition
                                                                                               (FStar.UInt128.plh
                                                                                                @x0
                                                                                                @x1)
                                                                                               (FStar.UInt128.phl
                                                                                                @x0
                                                                                                @x1))
                                                                                              (FStar.UInt128.pll_h
                                                                                               @x0
                                                                                               @x1))
                                                                                             (Prims.pow2
                                                                                              (BoxInt
                                                                                               32)))
                                                                                            (Prims.pow2
                                                                                             (BoxInt
                                                                                              32)))
                                                                                           (FStar.UInt128.pll_l
                                                                                            @x0
                                                                                            @x1))))
                                                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1120,2-1120,8)
                                                                                        (forall
                                                                                          ((@x26
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x26
                                                                                             Prims.unit)
                                                                                            ;; def=FStar.UInt128.fst(1120,9-1120,94); use=FStar.UInt128.fst(1120,2-1120,8)
                                                                                            (=
                                                                                             (FStar.UInt128.mul_wide_low
                                                                                              @x0
                                                                                              @x1)
                                                                                             (Prims.op_Addition
                                                                                              (Prims.op_Star
                                                                                               (Prims.op_Modulus
                                                                                                (Prims.op_Addition
                                                                                                 (Prims.op_Addition
                                                                                                  (FStar.UInt128.plh
                                                                                                   @x0
                                                                                                   @x1)
                                                                                                  (FStar.UInt128.phl
                                                                                                   @x0
                                                                                                   @x1))
                                                                                                 (FStar.UInt128.pll_h
                                                                                                  @x0
                                                                                                  @x1))
                                                                                                (Prims.pow2
                                                                                                 (BoxInt
                                                                                                  32)))
                                                                                               (Prims.pow2
                                                                                                (BoxInt
                                                                                                 32)))
                                                                                              (FStar.UInt128.pll_l
                                                                                               @x0
                                                                                               @x1))))
                                                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                           (and
                                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1121,10-1121,41)
                                                                                            (or
                                                                                             label_13
                                                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1121,10-1121,41)
                                                                                             (>=
                                                                                              (BoxInt_proj_0
                                                                                               (Prims.op_Addition
                                                                                                (Prims.op_Addition
                                                                                                 (FStar.UInt128.plh
                                                                                                  @x0
                                                                                                  @x1)
                                                                                                 (FStar.UInt128.phl
                                                                                                  @x0
                                                                                                  @x1))
                                                                                                (FStar.UInt128.pll_h
                                                                                                 @x0
                                                                                                 @x1)))
                                                                                              (BoxInt_proj_0
                                                                                               (BoxInt
                                                                                                0))))
                                                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                            (forall
                                                                                              ((@x27
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x27
                                                                                                 Prims.nat)
                                                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                (=
                                                                                                 @x27
                                                                                                 (Prims.op_Addition
                                                                                                  (Prims.op_Addition
                                                                                                   (FStar.UInt128.plh
                                                                                                    @x0
                                                                                                    @x1)
                                                                                                   (FStar.UInt128.phl
                                                                                                    @x0
                                                                                                    @x1))
                                                                                                  (FStar.UInt128.pll_h
                                                                                                   @x0
                                                                                                   @x1))))
                                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1121,2-1121,9)
                                                                                               (forall
                                                                                                 ((@x28
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x28
                                                                                                    Prims.unit)
                                                                                                   ;; def=FStar.UInt128.fst(222,8-222,45); use=FStar.UInt128.fst(1121,2-1121,9)
                                                                                                   (=
                                                                                                    (Prims.op_Star
                                                                                                     (Prims.op_Modulus
                                                                                                      (Prims.op_Addition
                                                                                                       (Prims.op_Addition
                                                                                                        (FStar.UInt128.plh
                                                                                                         @x0
                                                                                                         @x1)
                                                                                                        (FStar.UInt128.phl
                                                                                                         @x0
                                                                                                         @x1))
                                                                                                       (FStar.UInt128.pll_h
                                                                                                        @x0
                                                                                                        @x1))
                                                                                                      (Prims.pow2
                                                                                                       (BoxInt
                                                                                                        32)))
                                                                                                     (Prims.pow2
                                                                                                      (BoxInt
                                                                                                       32)))
                                                                                                    (Prims.op_Modulus
                                                                                                     (Prims.op_Star
                                                                                                      (Prims.op_Addition
                                                                                                       (Prims.op_Addition
                                                                                                        (FStar.UInt128.plh
                                                                                                         @x0
                                                                                                         @x1)
                                                                                                        (FStar.UInt128.phl
                                                                                                         @x0
                                                                                                         @x1))
                                                                                                       (FStar.UInt128.pll_h
                                                                                                        @x0
                                                                                                        @x1))
                                                                                                      (Prims.pow2
                                                                                                       (BoxInt
                                                                                                        32)))
                                                                                                     (Prims.op_Star
                                                                                                      (Prims.pow2
                                                                                                       (BoxInt
                                                                                                        32))
                                                                                                      (Prims.pow2
                                                                                                       (BoxInt
                                                                                                        32))))))
                                                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                  (and
                                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1122,12-1122,43)
                                                                                                   (or
                                                                                                    label_14
                                                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1122,12-1122,43)
                                                                                                    (>=
                                                                                                     (BoxInt_proj_0
                                                                                                      (Prims.op_Addition
                                                                                                       (Prims.op_Addition
                                                                                                        (FStar.UInt128.plh
                                                                                                         @x0
                                                                                                         @x1)
                                                                                                        (FStar.UInt128.phl
                                                                                                         @x0
                                                                                                         @x1))
                                                                                                       (FStar.UInt128.pll_h
                                                                                                        @x0
                                                                                                        @x1)))
                                                                                                     (BoxInt_proj_0
                                                                                                      (BoxInt
                                                                                                       0))))
                                                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                   (forall
                                                                                                     ((@x29
                                                                                                       Term))
                                                                                                    (! (implies
                                                                                                      (and
                                                                                                       (HasType
                                                                                                        @x29
                                                                                                        Prims.nat)
                                                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                       (=
                                                                                                        @x29
                                                                                                        (Prims.op_Addition
                                                                                                         (Prims.op_Addition
                                                                                                          (FStar.UInt128.plh
                                                                                                           @x0
                                                                                                           @x1)
                                                                                                          (FStar.UInt128.phl
                                                                                                           @x0
                                                                                                           @x1))
                                                                                                         (FStar.UInt128.pll_h
                                                                                                          @x0
                                                                                                          @x1))))
                                                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                      (and
                                                                                                       (implies
                                                                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                        (Valid
                                                                                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                         (FStar.UInt.size
                                                                                                          (FStar.UInt128.pll_l
                                                                                                           @x0
                                                                                                           @x1)
                                                                                                          (BoxInt
                                                                                                           32)))
                                                                                                        ;; def=FStar.UInt128.fst(1109,29-1109,40); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                        (and
                                                                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                         (or
                                                                                                          label_15
                                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                          (>=
                                                                                                           (BoxInt_proj_0
                                                                                                            (FStar.UInt128.pll_l
                                                                                                             @x0
                                                                                                             @x1))
                                                                                                           (BoxInt_proj_0
                                                                                                            (BoxInt
                                                                                                             0))))
                                                                                                         ;; def=FStar.UInt128.fst(1109,29-1109,40); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                         (or
                                                                                                          label_16
                                                                                                          ;; def=FStar.UInt128.fst(1109,29-1109,40); use=FStar.UInt128.fst(1122,44-1122,55)
                                                                                                          (<
                                                                                                           (BoxInt_proj_0
                                                                                                            (FStar.UInt128.pll_l
                                                                                                             @x0
                                                                                                             @x1))
                                                                                                           (BoxInt_proj_0
                                                                                                            (Prims.pow2
                                                                                                             (BoxInt
                                                                                                              32)))))))
                                                                                                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                       (forall
                                                                                                         ((@x30
                                                                                                           Term))
                                                                                                        (! (implies
                                                                                                          (and
                                                                                                           (HasType
                                                                                                            @x30
                                                                                                            Tm_refine_54b601985451a2432a353b711858af42)
                                                                                                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                           (=
                                                                                                            @x30
                                                                                                            (FStar.UInt128.pll_l
                                                                                                             @x0
                                                                                                             @x1)))
                                                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1122,2-1122,11)
                                                                                                          (forall
                                                                                                            ((@x31
                                                                                                              Term))
                                                                                                           (! (implies
                                                                                                             (and
                                                                                                              (HasType
                                                                                                               @x31
                                                                                                               Prims.unit)
                                                                                                              ;; def=FStar.UInt128.fst(1110,8-1110,66); use=FStar.UInt128.fst(1122,2-1122,11)
                                                                                                              (=
                                                                                                               (Prims.op_Addition
                                                                                                                (Prims.op_Modulus
                                                                                                                 (Prims.op_Star
                                                                                                                  (Prims.op_Addition
                                                                                                                   (Prims.op_Addition
                                                                                                                    (FStar.UInt128.plh
                                                                                                                     @x0
                                                                                                                     @x1)
                                                                                                                    (FStar.UInt128.phl
                                                                                                                     @x0
                                                                                                                     @x1))
                                                                                                                   (FStar.UInt128.pll_h
                                                                                                                    @x0
                                                                                                                    @x1))
                                                                                                                  (Prims.pow2
                                                                                                                   (BoxInt
                                                                                                                    32)))
                                                                                                                 (Prims.pow2
                                                                                                                  (BoxInt
                                                                                                                   64)))
                                                                                                                (FStar.UInt128.pll_l
                                                                                                                 @x0
                                                                                                                 @x1))
                                                                                                               (Prims.op_Modulus
                                                                                                                (Prims.op_Addition
                                                                                                                 (Prims.op_Star
                                                                                                                  (Prims.op_Addition
                                                                                                                   (Prims.op_Addition
                                                                                                                    (FStar.UInt128.plh
                                                                                                                     @x0
                                                                                                                     @x1)
                                                                                                                    (FStar.UInt128.phl
                                                                                                                     @x0
                                                                                                                     @x1))
                                                                                                                   (FStar.UInt128.pll_h
                                                                                                                    @x0
                                                                                                                    @x1))
                                                                                                                  (Prims.pow2
                                                                                                                   (BoxInt
                                                                                                                    32)))
                                                                                                                 (FStar.UInt128.pll_l
                                                                                                                  @x0
                                                                                                                  @x1))
                                                                                                                (Prims.pow2
                                                                                                                 (BoxInt
                                                                                                                  64)))))
                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                             (and
                                                                                                              (implies
                                                                                                               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1123,88-1123,95)
                                                                                                               (>
                                                                                                                (BoxInt_proj_0
                                                                                                                 (Prims.pow2
                                                                                                                  (BoxInt
                                                                                                                   64)))
                                                                                                                (BoxInt_proj_0
                                                                                                                 (BoxInt
                                                                                                                  0)))
                                                                                                               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1123,88-1123,95)
                                                                                                               (or
                                                                                                                label_17
                                                                                                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1123,88-1123,95)
                                                                                                                (not
                                                                                                                 (=
                                                                                                                  (Prims.pow2
                                                                                                                   (BoxInt
                                                                                                                    64))
                                                                                                                  (BoxInt
                                                                                                                   0)))))
                                                                                                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                              (forall
                                                                                                                ((@x32
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (HasType
                                                                                                                   @x32
                                                                                                                   Prims.nonzero)
                                                                                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                                  (=
                                                                                                                   @x32
                                                                                                                   (Prims.pow2
                                                                                                                    (BoxInt
                                                                                                                     64))))
                                                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                                 (forall
                                                                                                                   ((@x33
                                                                                                                     Term))
                                                                                                                  (! (implies
                                                                                                                    (and
                                                                                                                     (HasType
                                                                                                                      @x33
                                                                                                                      Prims.int)
                                                                                                                     ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                                     (=
                                                                                                                      (Prims.op_Modulus
                                                                                                                       (Prims.op_Addition
                                                                                                                        (Prims.op_Star
                                                                                                                         (Prims.op_Addition
                                                                                                                          (Prims.op_Addition
                                                                                                                           (FStar.UInt128.plh
                                                                                                                            @x0
                                                                                                                            @x1)
                                                                                                                           (FStar.UInt128.phl
                                                                                                                            @x0
                                                                                                                            @x1))
                                                                                                                          (FStar.UInt128.pll_h
                                                                                                                           @x0
                                                                                                                           @x1))
                                                                                                                         (Prims.pow2
                                                                                                                          (BoxInt
                                                                                                                           32)))
                                                                                                                        (FStar.UInt128.pll_l
                                                                                                                         @x0
                                                                                                                         @x1))
                                                                                                                       (Prims.pow2
                                                                                                                        (BoxInt
                                                                                                                         64)))
                                                                                                                      @x33))
                                                                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                                    (forall
                                                                                                                      ((@x34
                                                                                                                        Term))
                                                                                                                     (! (implies
                                                                                                                       (and
                                                                                                                        (HasType
                                                                                                                         @x34
                                                                                                                         Prims.prop)
                                                                                                                        ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(1115,2-1124,24)
                                                                                                                        (=
                                                                                                                         (Prims.eq2
                                                                                                                          U_zero
                                                                                                                          Prims.int
                                                                                                                          (FStar.UInt128.mul_wide_low
                                                                                                                           @x0
                                                                                                                           @x1)
                                                                                                                          (Prims.op_Modulus
                                                                                                                           (Prims.op_Addition
                                                                                                                            (Prims.op_Star
                                                                                                                             (Prims.op_Addition
                                                                                                                              (Prims.op_Addition
                                                                                                                               (FStar.UInt128.plh
                                                                                                                                @x0
                                                                                                                                @x1)
                                                                                                                               (FStar.UInt128.phl
                                                                                                                                @x0
                                                                                                                                @x1))
                                                                                                                              (FStar.UInt128.pll_h
                                                                                                                               @x0
                                                                                                                               @x1))
                                                                                                                             (Prims.pow2
                                                                                                                              (BoxInt
                                                                                                                               32)))
                                                                                                                            (FStar.UInt128.pll_l
                                                                                                                             @x0
                                                                                                                             @x1))
                                                                                                                           (Prims.pow2
                                                                                                                            (BoxInt
                                                                                                                             64))))
                                                                                                                         @x34))
                                                                                                                       ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1123,2-1123,8)
                                                                                                                       (and
                                                                                                                        ;; def=FStar.UInt128.fst(1123,9-1123,96); use=FStar.UInt128.fst(1123,2-1123,8)
                                                                                                                        (or
                                                                                                                         label_18
                                                                                                                         ;; def=FStar.UInt128.fst(1123,9-1123,96); use=FStar.UInt128.fst(1123,2-1123,8)
                                                                                                                         (=
                                                                                                                          (FStar.UInt128.mul_wide_low
                                                                                                                           @x0
                                                                                                                           @x1)
                                                                                                                          (Prims.op_Modulus
                                                                                                                           (Prims.op_Addition
                                                                                                                            (Prims.op_Star
                                                                                                                             (Prims.op_Addition
                                                                                                                              (Prims.op_Addition
                                                                                                                               (FStar.UInt128.plh
                                                                                                                                @x0
                                                                                                                                @x1)
                                                                                                                               (FStar.UInt128.phl
                                                                                                                                @x0
                                                                                                                                @x1))
                                                                                                                              (FStar.UInt128.pll_h
                                                                                                                               @x0
                                                                                                                               @x1))
                                                                                                                             (Prims.pow2
                                                                                                                              (BoxInt
                                                                                                                               32)))
                                                                                                                            (FStar.UInt128.pll_l
                                                                                                                             @x0
                                                                                                                             @x1))
                                                                                                                           (Prims.pow2
                                                                                                                            (BoxInt
                                                                                                                             64)))))
                                                                                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1123,2-1123,8)
                                                                                                                        (forall
                                                                                                                          ((@x35
                                                                                                                            Term))
                                                                                                                         (! (implies
                                                                                                                           (and
                                                                                                                            (HasType
                                                                                                                             @x35
                                                                                                                             Prims.unit)
                                                                                                                            ;; def=FStar.UInt128.fst(1123,9-1123,96); use=FStar.UInt128.fst(1123,2-1123,8)
                                                                                                                            (=
                                                                                                                             (FStar.UInt128.mul_wide_low
                                                                                                                              @x0
                                                                                                                              @x1)
                                                                                                                             (Prims.op_Modulus
                                                                                                                              (Prims.op_Addition
                                                                                                                               (Prims.op_Star
                                                                                                                                (Prims.op_Addition
                                                                                                                                 (Prims.op_Addition
                                                                                                                                  (FStar.UInt128.plh
                                                                                                                                   @x0
                                                                                                                                   @x1)
                                                                                                                                  (FStar.UInt128.phl
                                                                                                                                   @x0
                                                                                                                                   @x1))
                                                                                                                                 (FStar.UInt128.pll_h
                                                                                                                                  @x0
                                                                                                                                  @x1))
                                                                                                                                (Prims.pow2
                                                                                                                                 (BoxInt
                                                                                                                                  32)))
                                                                                                                               (FStar.UInt128.pll_l
                                                                                                                                @x0
                                                                                                                                @x1))
                                                                                                                              (Prims.pow2
                                                                                                                               (BoxInt
                                                                                                                                64)))))
                                                                                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1124,2-1124,20)
                                                                                                                           (forall
                                                                                                                             ((@x36
                                                                                                                               Term))
                                                                                                                            (! (implies
                                                                                                                              (and
                                                                                                                               (HasType
                                                                                                                                @x36
                                                                                                                                Prims.unit)
                                                                                                                               ;; def=FStar.UInt128.fst(1098,8-1099,70); use=FStar.UInt128.fst(1124,2-1124,20)
                                                                                                                               (=
                                                                                                                                (Prims.op_Modulus
                                                                                                                                 (Prims.op_Star
                                                                                                                                  (FStar.UInt64.v
                                                                                                                                   @x0)
                                                                                                                                  (FStar.UInt64.v
                                                                                                                                   @x1))
                                                                                                                                 (Prims.pow2
                                                                                                                                  (BoxInt
                                                                                                                                   64)))
                                                                                                                                (Prims.op_Modulus
                                                                                                                                 (Prims.op_Addition
                                                                                                                                  (Prims.op_Star
                                                                                                                                   (Prims.op_Addition
                                                                                                                                    (Prims.op_Addition
                                                                                                                                     (FStar.UInt128.plh
                                                                                                                                      @x0
                                                                                                                                      @x1)
                                                                                                                                     (FStar.UInt128.phl
                                                                                                                                      @x0
                                                                                                                                      @x1))
                                                                                                                                    (FStar.UInt128.pll_h
                                                                                                                                     @x0
                                                                                                                                     @x1))
                                                                                                                                   (Prims.pow2
                                                                                                                                    (BoxInt
                                                                                                                                     32)))
                                                                                                                                  (FStar.UInt128.pll_l
                                                                                                                                   @x0
                                                                                                                                   @x1))
                                                                                                                                 (Prims.pow2
                                                                                                                                  (BoxInt
                                                                                                                                   64)))))
                                                                                                                              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1124,2-1124,20)
                                                                                                                              (Valid
                                                                                                                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1124,2-1124,20)
                                                                                                                               (ApplyTT
                                                                                                                                @x2
                                                                                                                                @x36)))
                                                                                                                             :qid
                                                                                                                              @query.37)))
                                                                                                                          :qid
                                                                                                                           @query.36))))
                                                                                                                      :qid
                                                                                                                       @query.35)))
                                                                                                                   :qid
                                                                                                                    @query.34)))
                                                                                                                :qid
                                                                                                                 @query.33))))
                                                                                                            :qid
                                                                                                             @query.32)))
                                                                                                         :qid
                                                                                                          @query.31))))
                                                                                                     :qid
                                                                                                      @query.30))))
                                                                                                 :qid
                                                                                                  @query.29)))
                                                                                              :qid
                                                                                               @query.28))))
                                                                                          :qid
                                                                                           @query.27))))
                                                                                      :qid @query.26)))
                                                                                   :qid @query.25)))
                                                                                :qid @query.24)))
                                                                             :qid @query.23)))
                                                                          :qid @query.22))))
                                                                      :qid @query.21)))
                                                                   :qid @query.20))))
                                                               :qid @query.19))))
                                                           :qid @query.18))))
                                                       :qid @query.17)))
                                                    :qid @query.16)))
                                                 :qid @query.15)))
                                              :qid @query.14)))
                                           :qid @query.13))))
                                       :qid @query.12)))
                                    :qid @query.11)))
                                 :qid @query.10))))
                             :qid @query.9)))
                          :qid @query.8))))
                      :qid @query.7)))
                   :qid @query.6)))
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

; QUERY ID: (FStar.UInt128.mul_wide_low_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.product_high32’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1126,0-1127,92); use=FStar.UInt128.fst(1126,0-1127,92)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       (HasType @x1 (FStar.UInt64.t Dummy_value))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1127,31-1127,38)
       (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1127,31-1127,38)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1127,31-1127,38)
       (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.product_high32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(216,30-216,40); use=FStar.UInt128.fst(1133,2-1133,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1133,2-1133,16)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001))
    :qid refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
  :named refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; haseq for Tm_refine_afd51579b90d50ea23e03b743a1fa001
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_afd51579b90d50ea23e03b743a1fa001))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_afd51579b90d50ea23e03b743a1fa001))

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 32 ==
;         FStar.UInt128.phh x y * Prims.pow2 32 + FStar.UInt128.plh x y + FStar.UInt128.phl x y +
;         FStar.UInt128.pll_h x y ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Prims.pow2 32 * Prims.pow2 32 = Prims.pow2 64 ==>
;         (forall (pure_result: Prims.unit).
;             FStar.UInt64.v x * FStar.UInt64.v y ==
;             FStar.UInt128.phh x y * Prims.pow2 64 +
;             (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) *
;             Prims.pow2 32 +
;             FStar.UInt128.pll_l x y ==>
;             (forall (pure_result: Prims.unit).
;                 (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y +
;                   FStar.UInt128.phh x y * Prims.pow2 32 * Prims.pow2 32) /
;                 Prims.pow2 32 =
;                 (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) /
;                 Prims.pow2 32 +
;                 FStar.UInt128.phh x y * Prims.pow2 32 ==>
;                 FStar.UInt128.phh x y * Prims.pow2 32 >= 0 /\
;                 (forall (return_val: Prims.nat).
;                     return_val == FStar.UInt128.phh x y * Prims.pow2 32 ==>
;                     (Prims.pow2 32 > 0 ==> Prims.pow2 32 >= 0 /\ Prims.pow2 32 > 0) /\
;                     (forall (return_val: k: Prims.nat{k > 0}).
;                         return_val == Prims.pow2 32 ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.UInt128.phh x y * Prims.pow2 32 * Prims.pow2 32 / Prims.pow2 32 ==
;                             FStar.UInt128.phh x y * Prims.pow2 32 ==>
;                             FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y >=
;                             0 /\
;                             (forall (return_val: Prims.nat).
;                                 return_val ==
;                                 FStar.UInt128.plh x y + FStar.UInt128.phl x y +
;                                 FStar.UInt128.pll_h x y ==>
;                                 (Prims.pow2 32 > 0 ==> Prims.pow2 32 >= 0 /\ Prims.pow2 32 > 0) /\
;                                 (forall (return_val: k: Prims.nat{k > 0}).
;                                     return_val == Prims.pow2 32 ==>
;                                     (forall (pure_result: Prims.unit).
;                                         (FStar.UInt128.plh x y + FStar.UInt128.phl x y +
;                                           FStar.UInt128.pll_h x y) *
;                                         Prims.pow2 32 /
;                                         Prims.pow2 32 ==
;                                         FStar.UInt128.plh x y + FStar.UInt128.phl x y +
;                                         FStar.UInt128.pll_h x y ==>
;                                         (FStar.UInt.size (FStar.UInt128.pll_l x y) 32 ==>
;                                           FStar.UInt128.pll_l x y >= 0) /\
;                                         (forall (return_val: Prims.nat).
;                                             return_val == FStar.UInt128.pll_l x y ==>
;                                             (Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0) /\
;                                             (forall (return_val: Prims.nonzero).
;                                                 return_val == Prims.pow2 32 ==>
;                                                 FStar.UInt128.pll_l x y < Prims.pow2 32 /\
;                                                 (forall (pure_result: Prims.unit).
;                                                     FStar.UInt128.pll_l x y / Prims.pow2 32 = 0 ==>
;                                                     p pure_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let product_high32’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1130,2-1135,51)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(1127,8-1127,92); use=FStar.UInt128.fst(1130,2-1135,51)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1127,8-1127,92); use=FStar.UInt128.fst(1130,2-1135,51)
               (=
                (Prims.op_Division
                 (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (Prims.pow2 (BoxInt 32)))
                (Prims.op_Addition
                 (Prims.op_Addition
                  (Prims.op_Addition
                   (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32)))
                   (FStar.UInt128.plh @x0 @x1))
                  (FStar.UInt128.phl @x0 @x1))
                 (FStar.UInt128.pll_h @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1130,2-1135,51)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1130,2-1135,51)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1130,2-1135,51)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1130,2-1135,51)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1130,7-1130,16)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(1130,7-1130,16)
             (=
              (Prims.op_Star (Prims.pow2 (BoxInt 32)) (Prims.pow2 (BoxInt 32)))
              (Prims.pow2 (BoxInt 64))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1131,2-1131,16)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.unit)
                ;; def=FStar.UInt128.fst(1090,8-1092,40); use=FStar.UInt128.fst(1131,2-1131,16)
                (=
                 (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (Prims.op_Addition
                  (Prims.op_Addition
                   (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 64)))
                   (Prims.op_Star
                    (Prims.op_Addition
                     (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                     (FStar.UInt128.pll_h @x0 @x1))
                    (Prims.pow2 (BoxInt 32))))
                  (FStar.UInt128.pll_l @x0 @x1))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1132,7-1132,30)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.unit)
                   ;; def=FStar.Math.Lemmas.fsti(312,8-312,39); use=FStar.UInt128.fst(1132,7-1132,30)
                   (=
                    (Prims.op_Division
                     (Prims.op_Addition
                      (Prims.op_Addition
                       (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                       (FStar.UInt128.pll_h @x0 @x1))
                      (Prims.op_Star
                       (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32)))
                       (Prims.pow2 (BoxInt 32))))
                     (Prims.pow2 (BoxInt 32)))
                    (Prims.op_Addition
                     (Prims.op_Division
                      (Prims.op_Addition
                       (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                       (FStar.UInt128.pll_h @x0 @x1))
                      (Prims.pow2 (BoxInt 32)))
                     (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32))))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1130,2-1135,51)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1133,17-1133,36)
                   (or
                    label_3
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1133,17-1133,36)
                    (>=
                     (BoxInt_proj_0
                      (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32))))
                     (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1130,2-1135,51)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Prims.nat)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1130,2-1135,51)
                       (= @x6 (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32)))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1130,2-1135,51)
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1133,37-1133,46)
                        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1133,37-1133,46)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1133,37-1133,46)
                         (or
                          label_4
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1133,37-1133,46)
                          (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1133,37-1133,46)
                         (or
                          label_5
                          ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1133,37-1133,46)
                          (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1130,2-1135,51)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1130,2-1135,51)
                           (= @x7 (Prims.pow2 (BoxInt 32))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1133,2-1133,16)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.unit)
                              ;; def=FStar.UInt128.fst(217,8-217,26); use=FStar.UInt128.fst(1133,2-1133,16)
                              (=
                               (Prims.op_Division
                                (Prims.op_Star
                                 (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32)))
                                 (Prims.pow2 (BoxInt 32)))
                                (Prims.pow2 (BoxInt 32)))
                               (Prims.op_Star (FStar.UInt128.phh @x0 @x1) (Prims.pow2 (BoxInt 32)))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1130,2-1135,51)
                             (and
                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1134,17-1134,48)
                              (or
                               label_6
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1134,17-1134,48)
                               (>=
                                (BoxInt_proj_0
                                 (Prims.op_Addition
                                  (Prims.op_Addition
                                   (FStar.UInt128.plh @x0 @x1)
                                   (FStar.UInt128.phl @x0 @x1))
                                  (FStar.UInt128.pll_h @x0 @x1)))
                                (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1130,2-1135,51)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.nat)
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1130,2-1135,51)
                                  (=
                                   @x9
                                   (Prims.op_Addition
                                    (Prims.op_Addition
                                     (FStar.UInt128.plh @x0 @x1)
                                     (FStar.UInt128.phl @x0 @x1))
                                    (FStar.UInt128.pll_h @x0 @x1))))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1130,2-1135,51)
                                 (and
                                  (implies
                                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1134,49-1134,58)
                                   (>
                                    (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))
                                    (BoxInt_proj_0 (BoxInt 0)))
                                   ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1134,49-1134,58)
                                   (and
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1134,49-1134,58)
                                    (or
                                     label_7
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1134,49-1134,58)
                                     (>=
                                      (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))
                                      (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1134,49-1134,58)
                                    (or
                                     label_8
                                     ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(1134,49-1134,58)
                                     (>
                                      (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))
                                      (BoxInt_proj_0 (BoxInt 0))))))
                                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1130,2-1135,51)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (and
                                      (HasType @x10 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1130,2-1135,51)
                                      (= @x10 (Prims.pow2 (BoxInt 32))))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1134,2-1134,16)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 Prims.unit)
                                         ;; def=FStar.UInt128.fst(217,8-217,26); use=FStar.UInt128.fst(1134,2-1134,16)
                                         (=
                                          (Prims.op_Division
                                           (Prims.op_Star
                                            (Prims.op_Addition
                                             (Prims.op_Addition
                                              (FStar.UInt128.plh @x0 @x1)
                                              (FStar.UInt128.phl @x0 @x1))
                                             (FStar.UInt128.pll_h @x0 @x1))
                                            (Prims.pow2 (BoxInt 32)))
                                           (Prims.pow2 (BoxInt 32)))
                                          (Prims.op_Addition
                                           (Prims.op_Addition
                                            (FStar.UInt128.plh @x0 @x1)
                                            (FStar.UInt128.phl @x0 @x1))
                                           (FStar.UInt128.pll_h @x0 @x1))))
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1130,2-1135,51)
                                        (and
                                         (implies
                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1135,30-1135,41)
                                          (Valid
                                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1135,30-1135,41)
                                           (FStar.UInt.size
                                            (FStar.UInt128.pll_l @x0 @x1)
                                            (BoxInt 32)))
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1135,30-1135,41)
                                          (or
                                           label_9
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1135,30-1135,41)
                                           (>=
                                            (BoxInt_proj_0 (FStar.UInt128.pll_l @x0 @x1))
                                            (BoxInt_proj_0 (BoxInt 0)))))
                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1130,2-1135,51)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 Prims.nat)
                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1130,2-1135,51)
                                             (= @x12 (FStar.UInt128.pll_l @x0 @x1)))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1130,2-1135,51)
                                            (and
                                             (implies
                                              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1135,42-1135,51)
                                              (>
                                               (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))
                                               (BoxInt_proj_0 (BoxInt 0)))
                                              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1135,42-1135,51)
                                              (or
                                               label_10
                                               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1135,42-1135,51)
                                               (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
                                             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1130,2-1135,51)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x13 Prims.nonzero)
                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1130,2-1135,51)
                                                 (= @x13 (Prims.pow2 (BoxInt 32))))
                                                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1135,7-1135,29)
                                                (and
                                                 ;; def=FStar.Math.Lemmas.fsti(279,18-279,23); use=FStar.UInt128.fst(1135,7-1135,29)
                                                 (or
                                                  label_11
                                                  ;; def=FStar.Math.Lemmas.fsti(279,18-279,23); use=FStar.UInt128.fst(1135,7-1135,29)
                                                  (<
                                                   (BoxInt_proj_0 (FStar.UInt128.pll_l @x0 @x1))
                                                   (BoxInt_proj_0 (Prims.pow2 (BoxInt 32)))))
                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1135,7-1135,29)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x14 Prims.unit)
                                                     ;; def=FStar.Math.Lemmas.fsti(279,34-279,43); use=FStar.UInt128.fst(1135,7-1135,29)
                                                     (=
                                                      (Prims.op_Division
                                                       (FStar.UInt128.pll_l @x0 @x1)
                                                       (Prims.pow2 (BoxInt 32)))
                                                      (BoxInt 0)))
                                                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1135,7-1135,29)
                                                    (Valid
                                                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1135,7-1135,29)
                                                     (ApplyTT @x2 @x14)))
                                                   :qid @query.14))))
                                               :qid @query.13))))
                                           :qid @query.12))))
                                       :qid @query.11)))
                                    :qid @query.10))))
                                :qid @query.9))))
                            :qid @query.8)))
                         :qid @query.7))))
                     :qid @query.6))))
                 :qid @query.5)))
              :qid @query.4)))
           :qid @query.3)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (FStar.UInt128.product_high32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 64 ==>
;       (forall (any_result: Prims.int).
;           FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 64 == any_result ==>
;           Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.product_high_expand’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1138,0-1139,94); use=FStar.UInt128.fst(1138,0-1139,94)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       (HasType @x1 (FStar.UInt64.t Dummy_value))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1139,8-1139,94)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1139,31-1139,38)
        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1139,31-1139,38)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1139,31-1139,38)
         (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1139,8-1139,94)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1139,8-1139,94)
           (= @x3 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1139,8-1139,94)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1139,8-1139,94)
              (=
               (Prims.op_Division
                (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (Prims.pow2 (BoxInt 64)))
               @x4)
              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1139,86-1139,93)
              (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1139,86-1139,93)
             (or
              label_2
              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1139,86-1139,93)
              (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt128.product_high_expand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt128.mul_wide_high (Term Term) Term)
; Equation for FStar.UInt128.mul_wide_high
;;; Fact-ids: Name FStar.UInt128.mul_wide_high; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1010,4-1010,17); use=FStar.UInt128.fst(1010,4-1010,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.mul_wide_high @x0 @x1)
     (Prims.op_Addition
      (Prims.op_Addition
       (FStar.UInt128.phh @x0 @x1)
       (Prims.op_Division
        (Prims.op_Addition (FStar.UInt128.phl @x0 @x1) (FStar.UInt128.pll_h @x0 @x1))
        (Prims.pow2 (BoxInt 32))))
      (Prims.op_Division
       (Prims.op_Addition
        (FStar.UInt128.plh @x0 @x1)
        (Prims.op_Modulus
         (Prims.op_Addition (FStar.UInt128.phl @x0 @x1) (FStar.UInt128.pll_h @x0 @x1))
         (Prims.pow2 (BoxInt 32))))
       (Prims.pow2 (BoxInt 32)))))
    :pattern ((FStar.UInt128.mul_wide_high @x0 @x1))
    :qid equation_FStar.UInt128.mul_wide_high))
  :named equation_FStar.UInt128.mul_wide_high))
; free var typing
;;; Fact-ids: Name FStar.UInt128.mul_wide_high; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1010,4-1010,17); use=FStar.UInt128.fst(1010,4-1010,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt128.mul_wide_high @x0 @x1) Prims.int))
    :pattern ((FStar.UInt128.mul_wide_high @x0 @x1))
    :qid typing_FStar.UInt128.mul_wide_high))
  :named typing_FStar.UInt128.mul_wide_high))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(211,27-211,39); use=FStar.UInt128.fst(1144,2-1144,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(1144,2-1144,13)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001))
    :qid refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
  :named refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; haseq for Tm_refine_afd51579b90d50ea23e03b743a1fa001
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_afd51579b90d50ea23e03b743a1fa001))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_afd51579b90d50ea23e03b743a1fa001))

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 64 ==
;         FStar.UInt128.phh x y +
;         (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) / Prims.pow2 32 ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Prims.pow2 32 * Prims.pow2 32 = Prims.pow2 64 ==>
;         FStar.UInt128.mul_wide_high x y >= 0 /\
;         (forall (return_val: Prims.nat).
;             return_val == FStar.UInt128.mul_wide_high x y ==>
;             (Prims.pow2 32 > 0 ==> Prims.pow2 32 >= 0 /\ Prims.pow2 32 > 0) /\
;             (forall (return_val: m1: Prims.nat{m1 > 0}).
;                 return_val == Prims.pow2 32 ==>
;                 (Prims.pow2 32 > 0 ==> Prims.pow2 32 >= 0 /\ Prims.pow2 32 > 0) /\
;                 (forall (return_val: m2: Prims.nat{m2 > 0}).
;                     return_val == Prims.pow2 32 ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.UInt128.mul_wide_high x y / (Prims.pow2 32 * Prims.pow2 32) ==
;                         FStar.UInt128.mul_wide_high x y / Prims.pow2 32 / Prims.pow2 32 ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 32 ==
;                             FStar.UInt128.phh x y * Prims.pow2 32 + FStar.UInt128.plh x y +
;                             FStar.UInt128.phl x y +
;                             FStar.UInt128.pll_h x y ==>
;                             (forall (pure_result: Prims.unit).
;                                 (FStar.UInt128.plh x y + FStar.UInt128.phl x y +
;                                   FStar.UInt128.pll_h x y +
;                                   FStar.UInt128.phh x y * Prims.pow2 32) /
;                                 Prims.pow2 32 =
;                                 (FStar.UInt128.plh x y + FStar.UInt128.phl x y +
;                                   FStar.UInt128.pll_h x y) /
;                                 Prims.pow2 32 +
;                                 FStar.UInt128.phh x y ==>
;                                 (forall (any_result: Prims.unit). p any_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let product_high_expand’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1143,2-1147,4)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(1139,8-1139,94); use=FStar.UInt128.fst(1143,2-1147,4)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1139,8-1139,94); use=FStar.UInt128.fst(1143,2-1147,4)
               (=
                (Prims.op_Division
                 (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                 (Prims.pow2 (BoxInt 64)))
                (Prims.op_Addition
                 (FStar.UInt128.phh @x0 @x1)
                 (Prims.op_Division
                  (Prims.op_Addition
                   (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                   (FStar.UInt128.pll_h @x0 @x1))
                  (Prims.pow2 (BoxInt 32)))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1143,2-1147,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1143,2-1147,4)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1143,2-1147,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1143,2-1147,4)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1143,7-1143,16)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(1143,7-1143,16)
             (=
              (Prims.op_Star (Prims.pow2 (BoxInt 32)) (Prims.pow2 (BoxInt 32)))
              (Prims.pow2 (BoxInt 64))))
            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1143,2-1147,4)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1144,14-1144,33)
             (or
              label_3
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1144,14-1144,33)
              (>= (BoxInt_proj_0 (FStar.UInt128.mul_wide_high @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1143,2-1147,4)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1143,2-1147,4)
                 (= @x4 (FStar.UInt128.mul_wide_high @x0 @x1)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1143,2-1147,4)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1144,34-1144,43)
                  (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(1144,34-1144,43)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1144,34-1144,43)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1144,34-1144,43)
                    (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(1144,34-1144,43)
                   (or
                    label_5
                    ;; def=FStar.UInt128.fst(211,34-211,38); use=FStar.UInt128.fst(1144,34-1144,43)
                    (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1143,2-1147,4)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1143,2-1147,4)
                     (= @x5 (Prims.pow2 (BoxInt 32))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1143,2-1147,4)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1144,44-1144,53)
                      (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(1144,44-1144,53)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1144,44-1144,53)
                       (or
                        label_6
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1144,44-1144,53)
                        (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(1144,44-1144,53)
                       (or
                        label_7
                        ;; def=FStar.UInt128.fst(211,50-211,54); use=FStar.UInt128.fst(1144,44-1144,53)
                        (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1143,2-1147,4)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1143,2-1147,4)
                         (= @x6 (Prims.pow2 (BoxInt 32))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1144,2-1144,13)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.unit)
                            ;; def=FStar.UInt128.fst(212,8-212,38); use=FStar.UInt128.fst(1144,2-1144,13)
                            (=
                             (Prims.op_Division
                              (FStar.UInt128.mul_wide_high @x0 @x1)
                              (Prims.op_Star (Prims.pow2 (BoxInt 32)) (Prims.pow2 (BoxInt 32))))
                             (Prims.op_Division
                              (Prims.op_Division
                               (FStar.UInt128.mul_wide_high @x0 @x1)
                               (Prims.pow2 (BoxInt 32)))
                              (Prims.pow2 (BoxInt 32)))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1145,2-1145,16)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Prims.unit)
                               ;; def=FStar.UInt128.fst(1127,8-1127,92); use=FStar.UInt128.fst(1145,2-1145,16)
                               (=
                                (Prims.op_Division
                                 (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                                 (Prims.pow2 (BoxInt 32)))
                                (Prims.op_Addition
                                 (Prims.op_Addition
                                  (Prims.op_Addition
                                   (Prims.op_Star
                                    (FStar.UInt128.phh @x0 @x1)
                                    (Prims.pow2 (BoxInt 32)))
                                   (FStar.UInt128.plh @x0 @x1))
                                  (FStar.UInt128.phl @x0 @x1))
                                 (FStar.UInt128.pll_h @x0 @x1))))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1146,7-1146,30)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.unit)
                                  ;; def=FStar.Math.Lemmas.fsti(312,8-312,39); use=FStar.UInt128.fst(1146,7-1146,30)
                                  (=
                                   (Prims.op_Division
                                    (Prims.op_Addition
                                     (Prims.op_Addition
                                      (Prims.op_Addition
                                       (FStar.UInt128.plh @x0 @x1)
                                       (FStar.UInt128.phl @x0 @x1))
                                      (FStar.UInt128.pll_h @x0 @x1))
                                     (Prims.op_Star
                                      (FStar.UInt128.phh @x0 @x1)
                                      (Prims.pow2 (BoxInt 32))))
                                    (Prims.pow2 (BoxInt 32)))
                                   (Prims.op_Addition
                                    (Prims.op_Division
                                     (Prims.op_Addition
                                      (Prims.op_Addition
                                       (FStar.UInt128.plh @x0 @x1)
                                       (FStar.UInt128.phl @x0 @x1))
                                      (FStar.UInt128.pll_h @x0 @x1))
                                     (Prims.pow2 (BoxInt 32)))
                                    (FStar.UInt128.phh @x0 @x1))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1143,2-1147,4)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (HasType @x10 Prims.unit)
                                    ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(1143,2-1147,4)
                                    (Valid
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(1143,2-1147,4)
                                     (ApplyTT @x2 @x10)))
                                   :qid @query.10)))
                                :qid @query.9)))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6))))
                   :qid @query.5))))
               :qid @query.4))))
           :qid @query.3)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 7500000)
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

; QUERY ID: (FStar.UInt128.product_high_expand, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.nat) (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k > 0 ==> k <> 0) /\
;   (forall (any_result: Prims.pos).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           n % k == any_result ==>
;           (forall (any_result: Prims.int).
;               n - n % k == any_result ==>
;               (k > 0 ==> k <> 0) /\
;               (forall (any_result: Prims.pos).
;                   k == any_result ==>
;                   (forall (any_result: Prims.int).
;                       (n - n % k) / k == any_result ==>
;                       (forall (any_result: Prims.int).
;                           (n - n % k) / k * k == any_result ==> k > 0 ==> k <> 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.mod_spec_multiply’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1150,0-1151,38); use=FStar.UInt128.fst(1150,0-1151,38)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.pos)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1151,8-1151,38)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1151,16-1151,17)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1151,16-1151,17)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1151,16-1151,17)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1151,8-1151,38)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1151,8-1151,38)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1151,8-1151,38)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1151,8-1151,38)
              (= (Prims.op_Modulus @x0 @x1) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1151,8-1151,38)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1151,8-1151,38)
                 (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x5))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1151,8-1151,38)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1151,21-1151,22)
                  (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1151,21-1151,22)
                  (or
                   label_2
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1151,21-1151,22)
                   (not (= @x1 (BoxInt 0)))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1151,8-1151,38)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.pos)
                     ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1151,8-1151,38)
                     (= @x1 @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1151,8-1151,38)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.int)
                        ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1151,8-1151,38)
                        (=
                         (Prims.op_Division
                          (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1))
                          @x1)
                         @x7))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1151,8-1151,38)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.int)
                           ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1151,8-1151,38)
                           (=
                            (Prims.op_Star
                             (Prims.op_Division
                              (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1))
                              @x1)
                             @x1)
                            @x8)
                           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1151,36-1151,37)
                           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1151,36-1151,37)
                          (or
                           label_3
                           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1151,36-1151,37)
                           (not (= @x1 (BoxInt 0)))))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.mod_spec_multiply, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (n - n % k) / k * k == n - n % k ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit). n = n % k + (n - n % k) / k * k ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_spec_multiply’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1153,2-1153,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1153,2-1153,26)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1151,8-1151,38); use=FStar.UInt128.fst(1153,2-1153,26)
               (=
                (Prims.op_Star
                 (Prims.op_Division (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x1)
                 @x1)
                (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1153,2-1153,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1153,2-1153,26)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1153,2-1153,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1153,2-1153,26)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1153,2-1153,26)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Math.Lemmas.fsti(247,36-247,55); use=FStar.UInt128.fst(1153,7-1153,22)
             (=
              @x0
              (Prims.op_Addition
               (Prims.op_Modulus @x0 @x1)
               (Prims.op_Star
                (Prims.op_Division (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x1)
                @x1))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1153,2-1153,26)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1153,2-1153,26)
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

; QUERY ID: (FStar.UInt128.mod_spec_multiply, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.nat) (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k > 0 ==> k <> 0) /\
;   (forall (any_result: Prims.pos).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           n % k == any_result ==>
;           (forall (any_result: Prims.int). n - n % k == any_result ==> k > 0 ==> k <> 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.mod_spec_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1155,0-1155,61); use=FStar.UInt128.fst(1155,0-1155,61)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.pos)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1155,41-1155,61)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1155,49-1155,50)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1155,49-1155,50)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1155,49-1155,50)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1155,41-1155,61)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt128.fst(1155,41-1155,61); use=FStar.UInt128.fst(1155,41-1155,61)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1155,41-1155,61)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt128.fst(1155,41-1155,61); use=FStar.UInt128.fst(1155,41-1155,61)
              (= (Prims.op_Modulus @x0 @x1) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1155,41-1155,61)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.UInt128.fst(1155,41-1155,61); use=FStar.UInt128.fst(1155,41-1155,61)
                 (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x5)
                 ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1155,54-1155,55)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1155,54-1155,55)
                (or
                 label_2
                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1155,54-1155,55)
                 (not (= @x1 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.mod_spec_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (n - n % k) % k == 0 ==> p pure_result) ==>
;     (k > 0 ==> k <> 0) /\
;     (forall (any_result: Prims.pos).
;         k == any_result ==>
;         (forall (any_result: Prims.int).
;             n % k == any_result ==>
;             (forall (any_result: Prims.int).
;                 n - n % k == any_result ==>
;                 (k > 0 ==> k <> 0) /\
;                 (forall (any_result: Prims.pos).
;                     k == any_result ==>
;                     (forall (any_result: Prims.int).
;                         n / k == any_result ==>
;                         (forall (any_result: Prims.int).
;                             n / k * k == any_result ==>
;                             (forall (any_result: Prims.prop).
;                                 n - n % k == n / k * k == any_result ==>
;                                 n - n % k == n / k * k /\
;                                 (forall (pure_result: Prims.unit).
;                                     n - n % k == n / k * k ==>
;                                     (k > 0 ==> k <> 0) /\
;                                     (forall (any_result: Prims.pos).
;                                         k == any_result ==>
;                                         (forall (any_result: Prims.int).
;                                             n / k == any_result ==>
;                                             (forall (pure_result: Prims.unit).
;                                                 n / k * k % k = 0 ==> p pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_spec_mod’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1157,2-1158,36)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt128.fst(1155,41-1155,61); use=FStar.UInt128.fst(1157,2-1158,36)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1155,41-1155,61); use=FStar.UInt128.fst(1157,2-1158,36)
               (=
                (Prims.op_Modulus (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x1)
                (BoxInt 0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1157,2-1158,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1157,2-1158,36)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1157,2-1158,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1157,2-1158,36)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1157,2-1158,36)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1157,16-1157,17)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1157,16-1157,17)
           (or
            label_3
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1157,16-1157,17)
            (not (= @x1 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt128.fst(1157,2-1158,36); use=FStar.UInt128.fst(1157,2-1158,36)
              (= @x1 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.int)
                 ;; def=FStar.UInt128.fst(1157,2-1158,36); use=FStar.UInt128.fst(1157,2-1158,36)
                 (= (Prims.op_Modulus @x0 @x1) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.int)
                    ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1157,2-1158,36)
                    (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x5))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1157,2-1158,36)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1157,25-1157,26)
                     (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1157,25-1157,26)
                     (or
                      label_4
                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1157,25-1157,26)
                      (not (= @x1 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.pos)
                        ;; def=FStar.UInt128.fst(1157,2-1158,36); use=FStar.UInt128.fst(1157,2-1158,36)
                        (= @x1 @x6))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.int)
                           ;; def=FStar.UInt128.fst(1157,2-1158,36); use=FStar.UInt128.fst(1157,2-1158,36)
                           (= (Prims.op_Division @x0 @x1) @x7))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.int)
                              ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(1157,2-1158,36)
                              (= (Prims.op_Star (Prims.op_Division @x0 @x1) @x1) @x8))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.prop)
                                 ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(1157,2-1158,36)
                                 (=
                                  (Prims.eq2
                                   U_zero
                                   Prims.int
                                   (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1))
                                   (Prims.op_Star (Prims.op_Division @x0 @x1) @x1))
                                  @x9))
                                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1157,2-1157,8)
                                (and
                                 ;; def=FStar.UInt128.fst(1157,9-1157,31); use=FStar.UInt128.fst(1157,2-1157,8)
                                 (or
                                  label_5
                                  ;; def=FStar.UInt128.fst(1157,9-1157,31); use=FStar.UInt128.fst(1157,2-1157,8)
                                  (=
                                   (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1))
                                   (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1157,2-1157,8)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Prims.unit)
                                     ;; def=FStar.UInt128.fst(1157,9-1157,31); use=FStar.UInt128.fst(1157,2-1157,8)
                                     (=
                                      (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1))
                                      (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1157,2-1158,36)
                                    (and
                                     (implies
                                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1158,32-1158,33)
                                      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1158,32-1158,33)
                                      (or
                                       label_6
                                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1158,32-1158,33)
                                       (not (= @x1 (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 Prims.pos)
                                         ;; def=FStar.UInt128.fst(1157,2-1158,36); use=FStar.UInt128.fst(1157,2-1158,36)
                                         (= @x1 @x11))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1157,2-1158,36)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType @x12 Prims.int)
                                            ;; def=FStar.Math.Lemmas.fsti(308,27-308,28); use=FStar.UInt128.fst(1157,2-1158,36)
                                            (= (Prims.op_Division @x0 @x1) @x12))
                                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1158,7-1158,28)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType @x13 Prims.unit)
                                               ;; def=FStar.Math.Lemmas.fsti(308,50-308,67); use=FStar.UInt128.fst(1158,7-1158,28)
                                               (=
                                                (Prims.op_Modulus
                                                 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)
                                                 @x1)
                                                (BoxInt 0)))
                                              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1158,7-1158,28)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1158,7-1158,28)
                                               (ApplyTT @x2 @x13)))
                                             :qid @query.13)))
                                          :qid @query.12)))
                                       :qid @query.11))))
                                   :qid @query.10))))
                               :qid @query.9)))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.mod_spec_mod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     n * k == m * k /\ (forall (pure_result: Prims.unit). n == m ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_injective’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt128.fst(1161,18-1161,34); use=FStar.UInt128.fst(1162,29-1162,31)
          (= (Prims.op_Star @x0 @x2) (Prims.op_Star @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1162,29-1162,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(1162,17-1162,25); use=FStar.UInt128.fst(1162,29-1162,31)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1162,17-1162,25); use=FStar.UInt128.fst(1162,29-1162,31)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1162,29-1162,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1162,29-1162,31)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1162,29-1162,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1162,29-1162,31)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.UInt128.mul_injective, 1)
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

; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k > 0 ==> k <> 0) /\
;   (forall (any_result: Prims.pos).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           n / k == any_result ==>
;           (k > 0 ==> k <> 0) /\
;           (forall (any_result: Prims.pos).
;               k == any_result ==>
;               (forall (any_result: Prims.int).
;                   m / k == any_result ==>
;                   (forall (any_result: Prims.int).
;                       n / k + m / k == any_result ==>
;                       (forall (any_result: Prims.int).
;                           (n / k + m / k) * k == any_result ==>
;                           (k > 0 ==> k <> 0) /\
;                           (forall (any_result: Prims.pos).
;                               k == any_result ==>
;                               (forall (any_result: Prims.int).
;                                   n % k == any_result ==>
;                                   (forall (any_result: Prims.int).
;                                       n - n % k == any_result ==> k > 0 ==> k <> 0)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.div_sum_combine1’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1164,0-1165,58); use=FStar.UInt128.fst(1164,0-1165,58)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1165,8-1165,58)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1165,14-1165,15)
        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,14-1165,15)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,14-1165,15)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
           (= @x2 @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.int)
              ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
              (= (Prims.op_Division @x0 @x2) @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1165,8-1165,58)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1165,22-1165,23)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,22-1165,23)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,22-1165,23)
                (not (= @x2 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.pos)
                  ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
                  (= @x2 @x6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.int)
                     ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
                     (= (Prims.op_Division @x1 @x2) @x7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.int)
                        ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
                        (=
                         (Prims.op_Addition (Prims.op_Division @x0 @x2) (Prims.op_Division @x1 @x2))
                         @x8))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 Prims.int)
                           ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1165,8-1165,58)
                           (=
                            (Prims.op_Star
                             (Prims.op_Addition
                              (Prims.op_Division @x0 @x2)
                              (Prims.op_Division @x1 @x2))
                             @x2)
                            @x9))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1165,8-1165,58)
                          (and
                           (implies
                            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1165,41-1165,42)
                            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,41-1165,42)
                            (or
                             label_3
                             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,41-1165,42)
                             (not (= @x2 (BoxInt 0)))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.pos)
                               ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
                               (= @x2 @x10))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 Prims.int)
                                  ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
                                  (= (Prims.op_Modulus @x0 @x2) @x11))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1165,8-1165,58)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.int)
                                     ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1165,8-1165,58)
                                     (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)) @x12)
                                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1165,55-1165,56)
                                     (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,55-1165,56)
                                    (or
                                     label_4
                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1165,55-1165,56)
                                     (not (= @x2 (BoxInt 0)))))
                                   :qid @query.9)))
                                :qid @query.8)))
                             :qid @query.7))))
                         :qid @query.6)))
                      :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.div_sum_combine1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (n / k + m / k) * k == n - n % k + (m - m % k) ==> p pure_result) ==>
;     (k > 0 ==> k <> 0) /\
;     (forall (any_result: Prims.pos).
;         k == any_result ==>
;         (forall (any_result: Prims.int).
;             n / k == any_result ==>
;             (k > 0 ==> k <> 0) /\
;             (forall (any_result: Prims.pos).
;                 k == any_result ==>
;                 (forall (any_result: Prims.int).
;                     m / k == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (n / k + m / k) * k = n / k * k + m / k * k ==>
;                         (k > 0 ==> k >= 0 /\ k > 0) /\
;                         (forall (any_result: Prims.pos).
;                             k == any_result ==>
;                             (forall (pure_result: Prims.unit).
;                                 n / k * k + n % k == n ==>
;                                 (k > 0 ==> k >= 0 /\ k > 0) /\
;                                 (forall (any_result: Prims.pos).
;                                     k == any_result ==>
;                                     (forall (pure_result: Prims.unit).
;                                         m / k * k + m % k == m ==>
;                                         (forall (any_result: Prims.unit). p any_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_sum_combine1’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1167,2-1170,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1167,2-1170,4)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1167,2-1170,4)
               (=
                (Prims.op_Star
                 (Prims.op_Addition (Prims.op_Division @x0 @x2) (Prims.op_Division @x1 @x2))
                 @x2)
                (Prims.op_Addition
                 (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                 (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1167,2-1170,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1167,2-1170,4)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1167,2-1170,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1167,2-1170,4)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1167,2-1170,4)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1167,36-1167,37)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1167,36-1167,37)
           (or
            label_3
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1167,36-1167,37)
            (not (= @x2 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.UInt128.fst(1167,2-1170,4); use=FStar.UInt128.fst(1167,2-1170,4)
              (= @x2 @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.Math.Lemmas.fsti(52,29-52,30); use=FStar.UInt128.fst(1167,2-1170,4)
                 (= (Prims.op_Division @x0 @x2) @x5))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1167,2-1170,4)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1167,44-1167,45)
                  (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1167,44-1167,45)
                  (or
                   label_4
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1167,44-1167,45)
                   (not (= @x2 (BoxInt 0)))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.pos)
                     ;; def=FStar.UInt128.fst(1167,2-1170,4); use=FStar.UInt128.fst(1167,2-1170,4)
                     (= @x2 @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.int)
                        ;; def=FStar.Math.Lemmas.fsti(52,38-52,39); use=FStar.UInt128.fst(1167,2-1170,4)
                        (= (Prims.op_Division @x1 @x2) @x7))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1167,7-1167,30)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.unit)
                           ;; def=FStar.Math.Lemmas.fsti(53,2-53,31); use=FStar.UInt128.fst(1167,7-1167,30)
                           (=
                            (Prims.op_Star
                             (Prims.op_Addition
                              (Prims.op_Division @x0 @x2)
                              (Prims.op_Division @x1 @x2))
                             @x2)
                            (Prims.op_Addition
                             (Prims.op_Star (Prims.op_Division @x0 @x2) @x2)
                             (Prims.op_Star (Prims.op_Division @x1 @x2) @x2))))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1167,2-1170,4)
                          (and
                           (implies
                            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1168,12-1168,13)
                            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                            ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(1168,12-1168,13)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1168,12-1168,13)
                             (or
                              label_5
                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1168,12-1168,13)
                              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(1168,12-1168,13)
                             (or
                              label_6
                              ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(1168,12-1168,13)
                              (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.pos)
                               ;; def=FStar.UInt128.fst(124,21-1166,26); use=FStar.UInt128.fst(1167,2-1170,4)
                               (= @x2 @x9))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1168,2-1168,9)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.unit)
                                  ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(1168,2-1168,9)
                                  (=
                                   (Prims.op_Addition
                                    (Prims.op_Star (Prims.op_Division @x0 @x2) @x2)
                                    (Prims.op_Modulus @x0 @x2))
                                   @x0))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1167,2-1170,4)
                                 (and
                                  (implies
                                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1169,12-1169,13)
                                   (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                   ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(1169,12-1169,13)
                                   (and
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1169,12-1169,13)
                                    (or
                                     label_7
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1169,12-1169,13)
                                     (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(1169,12-1169,13)
                                    (or
                                     label_8
                                     ;; def=FStar.UInt128.fst(124,27-124,32); use=FStar.UInt128.fst(1169,12-1169,13)
                                     (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.pos)
                                      ;; def=FStar.UInt128.fst(124,21-1166,26); use=FStar.UInt128.fst(1167,2-1170,4)
                                      (= @x2 @x11))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1169,2-1169,9)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.unit)
                                         ;; def=FStar.UInt128.fst(124,43-124,67); use=FStar.UInt128.fst(1169,2-1169,9)
                                         (=
                                          (Prims.op_Addition
                                           (Prims.op_Star (Prims.op_Division @x1 @x2) @x2)
                                           (Prims.op_Modulus @x1 @x2))
                                          @x1))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (HasType @x13 Prims.unit)
                                           ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                                           (Valid
                                            ;; def=Prims.fst(419,90-419,102); use=FStar.UInt128.fst(1167,2-1170,4)
                                            (ApplyTT @x3 @x13)))
                                          :qid @query.12)))
                                       :qid @query.11)))
                                    :qid @query.10))))
                                :qid @query.9)))
                             :qid @query.8))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5))))
               :qid @query.4)))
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

; QUERY ID: (FStar.UInt128.div_sum_combine1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (k: Prims.pos).
;   (forall (_: Prims.squash Prims.l_True). (* - Could not prove post-condition *) k > 0 ==> k <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). 0 % k == 0 ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_0’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1173,23-1173,25); use=FStar.UInt128.fst(1173,23-1173,25)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1173,23-1173,25)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1173,13-1173,14)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1173,23-1173,25)
           (not (= @x0 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1173,23-1173,25)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_2 (HasType @x2 Prims.unit))
               ;; def=FStar.UInt128.fst(1173,8-1173,20); use=FStar.UInt128.fst(1173,23-1173,25)
               (or
                label_3
                ;; def=FStar.UInt128.fst(1173,8-1173,20); use=FStar.UInt128.fst(1173,23-1173,25)
                (= (Prims.op_Modulus (BoxInt 0) @x0) (BoxInt 0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1173,23-1173,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1173,23-1173,25)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1173,23-1173,25)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1173,23-1173,25)
                (ApplyTT @x1 @x2)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.mod_0, 1)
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

; Encoding query formula : forall (n: Prims.nat) (k: Prims.pos).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (k > 0 ==> k <> 0) /\
;       (forall (any_result: Prims.pos).
;           k == any_result ==>
;           (forall (any_result: Prims.int).
;               n % k == any_result ==>
;               (forall (any_result: Prims.int). n - n % k == any_result ==> k > 0 ==> k <> 0)))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). (n - n % k) % k == 0 ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (n - n % k) % k == 0 ==> (forall (pure_result: Prims.unit). 0 % k == 0 ==> p pure_result))
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let n_minus_mod_exact’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1177,4-1178,11); use=FStar.UInt128.fst(1177,4-1178,11)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1177,4-1178,11)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1177,4-1178,11)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1176,20-1176,21)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1177,4-1178,11)
             (not (= @x1 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1177,4-1178,11)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.pos)
               ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1177,4-1178,11)
               (= @x1 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1177,4-1178,11)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.int)
                  ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1177,4-1178,11)
                  (= (Prims.op_Modulus @x0 @x1) @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1177,4-1178,11)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.int)
                     ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1177,4-1178,11)
                     (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x5)
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1177,4-1178,11)
                     (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1176,25-1176,26)
                    (or
                     label_2
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1177,4-1178,11)
                     (not (= @x1 (BoxInt 0)))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1177,4-1178,11)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1177,4-1178,11)
               (or
                label_4
                ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1177,4-1178,11)
                (=
                 (Prims.op_Modulus (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x1)
                 (BoxInt 0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1177,4-1178,11)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1177,4-1178,11)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1177,4-1178,11)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1177,4-1178,11)
                (ApplyTT @x2 @x3)))
             :qid @query.6)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1177,4-1177,16)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.UInt128.fst(1155,41-1155,61); use=FStar.UInt128.fst(1177,4-1177,16)
              (=
               (Prims.op_Modulus (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1)) @x1)
               (BoxInt 0)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1178,4-1178,9)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.UInt128.fst(1173,8-1173,20); use=FStar.UInt128.fst(1178,4-1178,9)
                 (= (Prims.op_Modulus (BoxInt 0) @x1) (BoxInt 0)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1178,4-1178,9)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1178,4-1178,9)
                 (ApplyTT @x2 @x4)))
               :qid @query.8)))
            :qid @query.7)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.n_minus_mod_exact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.nat) (k: Prims.pos).
;   (forall (_: Prims.squash Prims.l_True). (* - Could not prove post-condition *) k > 0 ==> k <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). 0 <= n - n % k ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_mod_gt_0’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1181,27-1181,29); use=FStar.UInt128.fst(1181,27-1181,29)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1181,27-1181,29)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1181,22-1181,23)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1181,27-1181,29)
           (not (= @x1 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1181,27-1181,29)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(1181,8-1181,24); use=FStar.UInt128.fst(1181,27-1181,29)
               (or
                label_3
                ;; def=FStar.UInt128.fst(1181,8-1181,24); use=FStar.UInt128.fst(1181,27-1181,29)
                (<=
                 (BoxInt_proj_0 (BoxInt 0))
                 (BoxInt_proj_0 (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x1))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1181,27-1181,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1181,27-1181,29)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1181,27-1181,29)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1181,27-1181,29)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x2 @x3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.sub_mod_gt_0, 1)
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

; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k > 0 ==> k <> 0) /\
;   (forall (any_result: Prims.pos).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           n % k == any_result ==>
;           (forall (any_result: Prims.int).
;               n - n % k == any_result ==>
;               (k > 0 ==> k <> 0) /\
;               (forall (any_result: Prims.pos).
;                   k == any_result ==>
;                   (forall (any_result: Prims.int).
;                       m % k == any_result ==>
;                       (forall (any_result: Prims.int).
;                           m - m % k == any_result ==>
;                           (forall (any_result: Prims.int).
;                               n - n % k + (m - m % k) == any_result ==>
;                               (k > 0 ==> k <> 0) /\
;                               (forall (any_result: Prims.pos).
;                                   k == any_result ==>
;                                   (forall (any_result: Prims.int).
;                                       (n - n % k + (m - m % k)) / k == any_result ==>
;                                       (forall (any_result: Prims.int).
;                                           (n - n % k + (m - m % k)) / k * k == any_result ==>
;                                           (k > 0 ==> k <> 0) /\
;                                           (forall (any_result: Prims.pos).
;                                               k == any_result ==>
;                                               (forall (any_result: Prims.int).
;                                                   n % k == any_result ==>
;                                                   (forall (any_result: Prims.int).
;                                                       n - n % k == any_result ==> k > 0 ==> k <> 0))
;                                           )))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.sum_rounded_mod_exact’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1183,0-1184,66); use=FStar.UInt128.fst(1183,0-1184,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1184,8-1184,66)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1184,17-1184,18)
        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,17-1184,18)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,17-1184,18)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
           (= @x2 @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.int)
              ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
              (= (Prims.op_Modulus @x0 @x2) @x5))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.int)
                 ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                 (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)) @x6))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1184,8-1184,66)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1184,29-1184,30)
                  (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,29-1184,30)
                  (or
                   label_2
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,29-1184,30)
                   (not (= @x2 (BoxInt 0)))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.pos)
                     ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                     (= @x2 @x7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.int)
                        ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                        (= (Prims.op_Modulus @x1 @x2) @x8))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 Prims.int)
                           ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                           (= (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)) @x9))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 Prims.int)
                              ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                              (=
                               (Prims.op_Addition
                                (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                                (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))
                               @x10))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1184,8-1184,66)
                             (and
                              (implies
                               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1184,35-1184,36)
                               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,35-1184,36)
                               (or
                                label_3
                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,35-1184,36)
                                (not (= @x2 (BoxInt 0)))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 Prims.pos)
                                  ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                                  (= @x2 @x11))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.int)
                                     ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                                     (=
                                      (Prims.op_Division
                                       (Prims.op_Addition
                                        (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                                        (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))
                                       @x2)
                                      @x12))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (and
                                        (HasType @x13 Prims.int)
                                        ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1184,8-1184,66)
                                        (=
                                         (Prims.op_Star
                                          (Prims.op_Division
                                           (Prims.op_Addition
                                            (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                                            (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))
                                           @x2)
                                          @x2)
                                         @x13))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1184,8-1184,66)
                                       (and
                                        (implies
                                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1184,51-1184,52)
                                         (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,51-1184,52)
                                         (or
                                          label_4
                                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,51-1184,52)
                                          (not (= @x2 (BoxInt 0)))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 Prims.pos)
                                            ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                                            (= @x2 @x14))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType @x15 Prims.int)
                                               ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                                               (= (Prims.op_Modulus @x0 @x2) @x15))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1184,8-1184,66)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 Prims.int)
                                                  ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1184,8-1184,66)
                                                  (=
                                                   (Prims.op_Subtraction
                                                    @x0
                                                    (Prims.op_Modulus @x0 @x2))
                                                   @x16)
                                                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1184,63-1184,64)
                                                  (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,63-1184,64)
                                                 (or
                                                  label_5
                                                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1184,63-1184,64)
                                                  (not (= @x2 (BoxInt 0)))))
                                                :qid @query.13)))
                                             :qid @query.12)))
                                          :qid @query.11))))
                                      :qid @query.10)))
                                   :qid @query.9)))
                                :qid @query.8))))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4))))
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

; QUERY ID: (FStar.UInt128.sum_rounded_mod_exact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (n - n % k + (m - m % k)) / k * k == n - n % k + (m - m % k) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (n - n % k) % k == 0 ==>
;         (forall (pure_result: Prims.unit).
;             (m - m % k) % k == 0 ==>
;             (forall (pure_result: Prims.unit).
;                 0 <= n - n % k ==>
;                 (forall (pure_result: Prims.unit).
;                     0 <= m - m % k ==>
;                     (k > 0 ==> k <> 0) /\
;                     (forall (any_result: Prims.pos).
;                         k == any_result ==>
;                         (forall (any_result: Prims.int).
;                             n % k == any_result ==>
;                             (forall (any_result: Prims.int).
;                                 n - n % k == any_result ==>
;                                 n - n % k >= 0 /\
;                                 (forall (return_val: Prims.nat).
;                                     return_val == n - n % k ==>
;                                     n - n % k == return_val ==>
;                                     (k > 0 ==> k <> 0) /\
;                                     (forall (any_result: Prims.pos).
;                                         k == any_result ==>
;                                         (forall (any_result: Prims.int).
;                                             m % k == any_result ==>
;                                             (forall (any_result: Prims.int).
;                                                 m - m % k == any_result ==>
;                                                 m - m % k >= 0 /\
;                                                 (forall (return_val: Prims.nat).
;                                                     return_val == m - m % k ==>
;                                                     m - m % k == return_val ==>
;                                                     (k > 0 ==> k >= 0 /\ k > 0) /\
;                                                     (forall (any_result: Prims.pos).
;                                                         k == any_result ==>
;                                                         (forall (pure_result: Prims.unit).
;                                                             ((n - n % k) % k + (m - m % k) % k) % k ==
;                                                             (n - n % k + (m - m % k)) % k ==>
;                                                             (k > 0 ==> k <> 0) /\
;                                                             (forall (any_result: Prims.pos).
;                                                                 k == any_result ==>
;                                                                 (forall (any_result: Prims.int).
;                                                                     n % k == any_result ==>
;                                                                     (forall (any_result: Prims.int).
;                                                                         n - n % k == any_result ==>
;                                                                         (k > 0 ==> k <> 0) /\
;                                                                         (forall (any_result:
;                                                                             Prims.pos).
;                                                                             k == any_result ==>
;                                                                             (forall (any_result:
;                                                                                 Prims.int).
;                                                                                 m % k == any_result ==>
;                                                                                 (forall (any_result:
;                                                                                     Prims.int).
;                                                                                     m - m % k ==
;                                                                                     any_result ==>
;                                                                                     (forall (any_result:
;                                                                                         Prims.int).
;                                                                                         n - n % k +
;                                                                                         (m - m % k) ==
;                                                                                         any_result ==>
;                                                                                         (n - n % k +
;                                                                                           (m - m % k)
;                                                                                         ) %
;                                                                                         k =
;                                                                                         0 /\
;                                                                                         (forall (pure_result:
;                                                                                             Prims.unit)
;                                                                                           .
;                                                                                             n -
;                                                                                             n % k +
;                                                                                             (m -
;                                                                                             m % k) =
;                                                                                             (n -
;                                                                                               n % k +
;                                                                                               (m -
;                                                                                               m % k)
;                                                                                             ) /
;                                                                                             k *
;                                                                                             k ==>
;                                                                                             p pure_result
;                                                                                             ))))))))
;                                                         ))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sum_rounded_mod_exact’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1187,2-1192,46)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1187,2-1192,46)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1187,2-1192,46)
               (=
                (Prims.op_Star
                 (Prims.op_Division
                  (Prims.op_Addition
                   (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                   (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))
                  @x2)
                 @x2)
                (Prims.op_Addition
                 (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                 (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1187,2-1192,46)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1187,2-1192,46)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1187,2-1192,46)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1187,2-1192,46)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1187,2-1187,19)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1187,2-1187,19)
             (=
              (Prims.op_Modulus (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)) @x2)
              (BoxInt 0)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1188,2-1188,19)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.UInt128.fst(1176,10-1176,32); use=FStar.UInt128.fst(1188,2-1188,19)
                (=
                 (Prims.op_Modulus (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)) @x2)
                 (BoxInt 0)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1189,2-1189,14)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.unit)
                   ;; def=FStar.UInt128.fst(1181,8-1181,24); use=FStar.UInt128.fst(1189,2-1189,14)
                   (<=
                    (BoxInt_proj_0 (BoxInt 0))
                    (BoxInt_proj_0 (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1190,2-1190,14)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.unit)
                      ;; def=FStar.UInt128.fst(1181,8-1181,24); use=FStar.UInt128.fst(1190,2-1190,14)
                      (<=
                       (BoxInt_proj_0 (BoxInt 0))
                       (BoxInt_proj_0 (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                     (and
                      (implies
                       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1191,17-1191,18)
                       (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1191,17-1191,18)
                       (or
                        label_3
                        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1191,17-1191,18)
                        (not (= @x2 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.pos)
                          ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                          (= @x2 @x8))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.int)
                             ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                             (= (Prims.op_Modulus @x0 @x2) @x9))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                            (forall ((@x10 Term))
                             (! (implies
                               (and
                                (HasType @x10 Prims.int)
                                ;; def=FStar.UInt128.fst(229,16-1191,19); use=FStar.UInt128.fst(1191,2-1191,19)
                                (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)) @x10))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1191,10-1191,19)
                                (or
                                 label_4
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1191,10-1191,19)
                                 (>=
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)))
                                  (BoxInt_proj_0 (BoxInt 0))))
                                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1187,2-1192,46)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 Prims.nat)
                                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1187,2-1192,46)
                                    (= @x11 (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)))
                                    ;; def=FStar.UInt128.fst(229,13-1191,19); use=FStar.UInt128.fst(1187,2-1192,46)
                                    (= (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2)) @x11))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                                   (and
                                    (implies
                                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1191,27-1191,28)
                                     (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1191,27-1191,28)
                                     (or
                                      label_5
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1191,27-1191,28)
                                      (not (= @x2 (BoxInt 0)))))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.pos)
                                        ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                        (= @x2 @x12))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType @x13 Prims.int)
                                           ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                           (= (Prims.op_Modulus @x1 @x2) @x13))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType @x14 Prims.int)
                                              ;; def=FStar.UInt128.fst(229,26-1191,29); use=FStar.UInt128.fst(1191,2-1191,29)
                                              (=
                                               (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2))
                                               @x14))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                                             (and
                                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1191,20-1191,29)
                                              (or
                                               label_6
                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1191,20-1191,29)
                                               (>=
                                                (BoxInt_proj_0
                                                 (Prims.op_Subtraction
                                                  @x1
                                                  (Prims.op_Modulus @x1 @x2)))
                                                (BoxInt_proj_0 (BoxInt 0))))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1187,2-1192,46)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x15 Prims.nat)
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1187,2-1192,46)
                                                  (=
                                                   @x15
                                                   (Prims.op_Subtraction
                                                    @x1
                                                    (Prims.op_Modulus @x1 @x2)))
                                                  ;; def=FStar.UInt128.fst(229,23-1191,29); use=FStar.UInt128.fst(1187,2-1192,46)
                                                  (=
                                                   (Prims.op_Subtraction
                                                    @x1
                                                    (Prims.op_Modulus @x1 @x2))
                                                   @x15))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                                                 (and
                                                  (implies
                                                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1191,30-1191,31)
                                                   (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                                   ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1191,30-1191,31)
                                                   (and
                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1191,30-1191,31)
                                                    (or
                                                     label_7
                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1191,30-1191,31)
                                                     (>=
                                                      (BoxInt_proj_0 @x2)
                                                      (BoxInt_proj_0 (BoxInt 0))))
                                                    ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1191,30-1191,31)
                                                    (or
                                                     label_8
                                                     ;; def=FStar.UInt128.fst(229,39-229,44); use=FStar.UInt128.fst(1191,30-1191,31)
                                                     (>
                                                      (BoxInt_proj_0 @x2)
                                                      (BoxInt_proj_0 (BoxInt 0))))))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x16 Prims.pos)
                                                      ;; def=FStar.UInt128.fst(229,33-1186,31); use=FStar.UInt128.fst(1187,2-1192,46)
                                                      (= @x2 @x16))
                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1191,2-1191,9)
                                                     (forall ((@x17 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x17 Prims.unit)
                                                         ;; def=FStar.UInt128.fst(230,8-230,48); use=FStar.UInt128.fst(1191,2-1191,9)
                                                         (=
                                                          (Prims.op_Modulus
                                                           (Prims.op_Addition
                                                            (Prims.op_Modulus
                                                             (Prims.op_Subtraction
                                                              @x0
                                                              (Prims.op_Modulus @x0 @x2))
                                                             @x2)
                                                            (Prims.op_Modulus
                                                             (Prims.op_Subtraction
                                                              @x1
                                                              (Prims.op_Modulus @x1 @x2))
                                                             @x2))
                                                           @x2)
                                                          (Prims.op_Modulus
                                                           (Prims.op_Addition
                                                            (Prims.op_Subtraction
                                                             @x0
                                                             (Prims.op_Modulus @x0 @x2))
                                                            (Prims.op_Subtraction
                                                             @x1
                                                             (Prims.op_Modulus @x1 @x2)))
                                                           @x2)))
                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                                                        (and
                                                         (implies
                                                          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1192,27-1192,28)
                                                          (>
                                                           (BoxInt_proj_0 @x2)
                                                           (BoxInt_proj_0 (BoxInt 0)))
                                                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1192,27-1192,28)
                                                          (or
                                                           label_9
                                                           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1192,27-1192,28)
                                                           (not (= @x2 (BoxInt 0)))))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                         (forall ((@x18 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x18 Prims.pos)
                                                             ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                                             (= @x2 @x18))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                            (forall ((@x19 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x19 Prims.int)
                                                                ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                (= (Prims.op_Modulus @x0 @x2) @x19))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                               (forall ((@x20 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x20 Prims.int)
                                                                   ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                   (=
                                                                    (Prims.op_Subtraction
                                                                     @x0
                                                                     (Prims.op_Modulus @x0 @x2))
                                                                    @x20))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                  (and
                                                                   (implies
                                                                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1192,41-1192,42)
                                                                    (>
                                                                     (BoxInt_proj_0 @x2)
                                                                     (BoxInt_proj_0 (BoxInt 0)))
                                                                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1192,41-1192,42)
                                                                    (or
                                                                     label_10
                                                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1192,41-1192,42)
                                                                     (not (= @x2 (BoxInt 0)))))
                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                   (forall ((@x21 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x21 Prims.pos)
                                                                       ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                       (= @x2 @x21))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                      (forall ((@x22 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x22 Prims.int)
                                                                          ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                          (=
                                                                           (Prims.op_Modulus @x1 @x2)
                                                                           @x22))
                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                         (forall ((@x23 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType @x23 Prims.int)
                                                                             ;; def=FStar.UInt128.fst(1187,2-1192,46); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                             (=
                                                                              (Prims.op_Subtraction
                                                                               @x1
                                                                               (Prims.op_Modulus
                                                                                @x1
                                                                                @x2))
                                                                              @x23))
                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                            (forall ((@x24 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x24
                                                                                 Prims.int)
                                                                                ;; def=FStar.Math.Lemmas.fsti(239,17-239,18); use=FStar.UInt128.fst(1187,2-1192,46)
                                                                                (=
                                                                                 (Prims.op_Addition
                                                                                  (Prims.op_Subtraction
                                                                                   @x0
                                                                                   (Prims.op_Modulus
                                                                                    @x0
                                                                                    @x2))
                                                                                  (Prims.op_Subtraction
                                                                                   @x1
                                                                                   (Prims.op_Modulus
                                                                                    @x1
                                                                                    @x2)))
                                                                                 @x24))
                                                                               ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                               (and
                                                                                ;; def=FStar.Math.Lemmas.fsti(240,12-240,23); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                                (or
                                                                                 label_11
                                                                                 ;; def=FStar.Math.Lemmas.fsti(240,12-240,23); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                                 (=
                                                                                  (Prims.op_Modulus
                                                                                   (Prims.op_Addition
                                                                                    (Prims.op_Subtraction
                                                                                     @x0
                                                                                     (Prims.op_Modulus
                                                                                      @x0
                                                                                      @x2))
                                                                                    (Prims.op_Subtraction
                                                                                     @x1
                                                                                     (Prims.op_Modulus
                                                                                      @x1
                                                                                      @x2)))
                                                                                   @x2)
                                                                                  (BoxInt 0)))
                                                                                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                                (forall
                                                                                  ((@x25 Term))
                                                                                 (! (implies
                                                                                   (and
                                                                                    (HasType
                                                                                     @x25
                                                                                     Prims.unit)
                                                                                    ;; def=FStar.Math.Lemmas.fsti(241,12-241,29); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                                    (=
                                                                                     (Prims.op_Addition
                                                                                      (Prims.op_Subtraction
                                                                                       @x0
                                                                                       (Prims.op_Modulus
                                                                                        @x0
                                                                                        @x2))
                                                                                      (Prims.op_Subtraction
                                                                                       @x1
                                                                                       (Prims.op_Modulus
                                                                                        @x1
                                                                                        @x2)))
                                                                                     (Prims.op_Star
                                                                                      (Prims.op_Division
                                                                                       (Prims.op_Addition
                                                                                        (Prims.op_Subtraction
                                                                                         @x0
                                                                                         (Prims.op_Modulus
                                                                                          @x0
                                                                                          @x2))
                                                                                        (Prims.op_Subtraction
                                                                                         @x1
                                                                                         (Prims.op_Modulus
                                                                                          @x1
                                                                                          @x2)))
                                                                                       @x2)
                                                                                      @x2)))
                                                                                   ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                                   (Valid
                                                                                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1192,7-1192,18)
                                                                                    (ApplyTT
                                                                                     @x3
                                                                                     @x25)))
                                                                                  :qid @query.24))))
                                                                              :qid @query.23)))
                                                                           :qid @query.22)))
                                                                        :qid @query.21)))
                                                                     :qid @query.20))))
                                                                 :qid @query.19)))
                                                              :qid @query.18)))
                                                           :qid @query.17))))
                                                       :qid @query.16)))
                                                    :qid @query.15))))
                                                :qid @query.14))))
                                            :qid @query.13)))
                                         :qid @query.12)))
                                      :qid @query.11))))
                                  :qid @query.10))))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7))))
                    :qid @query.6)))
                 :qid @query.5)))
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

; QUERY ID: (FStar.UInt128.sum_rounded_mod_exact, 2)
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

; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k > 0 ==> k <> 0) /\
;   (forall (any_result: Prims.pos).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           n / k == any_result ==>
;           (k > 0 ==> k <> 0) /\
;           (forall (any_result: Prims.pos).
;               k == any_result ==>
;               (forall (any_result: Prims.int).
;                   m / k == any_result ==>
;                   (forall (any_result: Prims.int).
;                       n / k + m / k == any_result ==>
;                       (k > 0 ==> k <> 0) /\
;                       (forall (any_result: Prims.pos).
;                           k == any_result ==>
;                           (forall (any_result: Prims.int).
;                               n % k == any_result ==>
;                               (forall (any_result: Prims.int).
;                                   m - n % k == any_result ==>
;                                   (forall (any_result: Prims.int).
;                                       n + (m - n % k) == any_result ==>
;                                       (k > 0 ==> k <> 0) /\
;                                       (forall (any_result: Prims.pos).
;                                           k == any_result ==>
;                                           (forall (any_result: Prims.int).
;                                               m % k == any_result ==>
;                                               (forall (any_result: Prims.int).
;                                                   n + (m - n % k) - m % k == any_result ==>
;                                                   k > 0 ==> k <> 0))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.div_sum_combine’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1195,0-1196,56); use=FStar.UInt128.fst(1195,0-1196,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1196,8-1196,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1196,13-1196,14)
        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,13-1196,14)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,13-1196,14)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
           (= @x2 @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.int)
              ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
              (= (Prims.op_Division @x0 @x2) @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1196,8-1196,56)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1196,21-1196,22)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,21-1196,22)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,21-1196,22)
                (not (= @x2 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.pos)
                  ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                  (= @x2 @x6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.int)
                     ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                     (= (Prims.op_Division @x1 @x2) @x7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.int)
                        ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1196,8-1196,56)
                        (=
                         (Prims.op_Addition (Prims.op_Division @x0 @x2) (Prims.op_Division @x1 @x2))
                         @x8))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1196,8-1196,56)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1196,40-1196,41)
                         (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,40-1196,41)
                         (or
                          label_3
                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,40-1196,41)
                          (not (= @x2 (BoxInt 0)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 Prims.pos)
                            ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                            (= @x2 @x9))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.int)
                               ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                               (= (Prims.op_Modulus @x0 @x2) @x10))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 Prims.int)
                                  ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                                  (= (Prims.op_Subtraction @x1 (Prims.op_Modulus @x0 @x2)) @x11))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.int)
                                     ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                                     (=
                                      (Prims.op_Addition
                                       @x0
                                       (Prims.op_Subtraction @x1 (Prims.op_Modulus @x0 @x2)))
                                      @x12))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1196,8-1196,56)
                                    (and
                                     (implies
                                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1196,49-1196,50)
                                      (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,49-1196,50)
                                      (or
                                       label_4
                                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,49-1196,50)
                                       (not (= @x2 (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 Prims.pos)
                                         ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                                         (= @x2 @x13))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 Prims.int)
                                            ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                                            (= (Prims.op_Modulus @x1 @x2) @x14))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1196,8-1196,56)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType @x15 Prims.int)
                                               ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1196,8-1196,56)
                                               (=
                                                (Prims.op_Subtraction
                                                 (Prims.op_Addition
                                                  @x0
                                                  (Prims.op_Subtraction
                                                   @x1
                                                   (Prims.op_Modulus @x0 @x2)))
                                                 (Prims.op_Modulus @x1 @x2))
                                                @x15)
                                               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1196,54-1196,55)
                                               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,54-1196,55)
                                              (or
                                               label_5
                                               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1196,54-1196,55)
                                               (not (= @x2 (BoxInt 0)))))
                                             :qid @query.12)))
                                          :qid @query.11)))
                                       :qid @query.10))))
                                   :qid @query.9)))
                                :qid @query.8)))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.div_sum_combine, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
; Encoding query formula : forall (n: Prims.nat) (m: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         n / k + m / k == (n + (m - n % k) - m % k) / k ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (n - n % k + (m - m % k)) / k * k == n - n % k + (m - m % k) ==>
;         (forall (pure_result: Prims.unit).
;             (n / k + m / k) * k == n - n % k + (m - m % k) ==>
;             (k > 0 ==> k <> 0) /\
;             (forall (any_result: Prims.pos).
;                 k == any_result ==>
;                 (forall (any_result: Prims.int).
;                     n / k == any_result ==>
;                     (k > 0 ==> k <> 0) /\
;                     (forall (any_result: Prims.pos).
;                         k == any_result ==>
;                         (forall (any_result: Prims.int).
;                             m / k == any_result ==>
;                             (forall (any_result: Prims.int).
;                                 n / k + m / k == any_result ==>
;                                 n / k + m / k >= 0 /\
;                                 (forall (return_val: Prims.nat).
;                                     return_val == n / k + m / k ==>
;                                     n / k + m / k == return_val ==>
;                                     (k > 0 ==> k <> 0) /\
;                                     (forall (any_result: Prims.pos).
;                                         k == any_result ==>
;                                         (forall (any_result: Prims.int).
;                                             n % k == any_result ==>
;                                             (forall (any_result: Prims.int).
;                                                 n - n % k == any_result ==>
;                                                 (k > 0 ==> k <> 0) /\
;                                                 (forall (any_result: Prims.pos).
;                                                     k == any_result ==>
;                                                     (forall (any_result: Prims.int).
;                                                         m % k == any_result ==>
;                                                         (forall (any_result: Prims.int).
;                                                             m - m % k == any_result ==>
;                                                             (forall (any_result: Prims.int).
;                                                                 n - n % k + (m - m % k) ==
;                                                                 any_result ==>
;                                                                 (k > 0 ==> k <> 0) /\
;                                                                 (forall (any_result: Prims.pos).
;                                                                     k == any_result ==>
;                                                                     (forall (any_result: Prims.int).
;                                                                         (n - n % k + (m - m % k)) /
;                                                                         k ==
;                                                                         any_result ==>
;                                                                         (n - n % k + (m - m % k)) /
;                                                                         k >=
;                                                                         0 /\
;                                                                         (forall (return_val:
;                                                                             Prims.nat).
;                                                                             return_val ==
;                                                                             (n - n % k + (m - m % k)
;                                                                             ) /
;                                                                             k ==>
;                                                                             (n - n % k + (m - m % k)
;                                                                             ) /
;                                                                             k ==
;                                                                             return_val ==>
;                                                                             (n / k + m / k) * k ==
;                                                                             (n - n % k + (m - m % k)
;                                                                             ) /
;                                                                             k *
;                                                                             k /\
;                                                                             (forall (pure_result:
;                                                                                 Prims.unit).
;                                                                                 n / k + m / k ==
;                                                                                 (n - n % k +
;                                                                                   (m - m % k)) /
;                                                                                 k ==>
;                                                                                 (k > 0 ==> k <> 0) /\
;                                                                                 (forall (any_result:
;                                                                                     Prims.pos).
;                                                                                     k == any_result ==>
;                                                                                     (forall (any_result:
;                                                                                         Prims.int).
;                                                                                         n % k ==
;                                                                                         any_result ==>
;                                                                                         (forall (any_result:
;                                                                                             Prims.int)
;                                                                                           .
;                                                                                             n + m -
;                                                                                             n % k ==
;                                                                                             any_result ==>
;                                                                                             (k > 0 ==>
;                                                                                               k <> 0
;                                                                                             ) /\
;                                                                                             (forall (any_result:
;                                                                                                 Prims.pos)
;                                                                                               .
;                                                                                                 k ==
;                                                                                                 any_result ==>
;                                                                                                 (forall
;                                                                                                     (any_result:
;                                                                                                     Prims.int)
;                                                                                                   .
;                                                                                                     m %
;                                                                                                     k ==
;                                                                                                     any_result ==>
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (any_result:
;                                                                                                         Prims.int)
;                                                                                                       .
;                                                                                                         n +
;                                                                                                         m -
;                                                                                                         n %
;                                                                                                         k -
;                                                                                                         m %
;                                                                                                         k ==
;                                                                                                         any_result ==>
;                                                                                                         (
;                                                                                                           k >
;                                                                                                           0 ==>
;                                                                                                           k <>
;                                                                                                           0
;                                                                                                         ) /\
;                                                                                                         (
;                                                                                                           forall
;                                                                                                             (any_result:
;                                                                                                             Prims.pos)
;                                                                                                           .
;                                                                                                             k ==
;                                                                                                             any_result ==>
;                                                                                                             (
;                                                                                                               forall
;                                                                                                                 (any_result:
;                                                                                                                 Prims.int)
;                                                                                                               .
;                                                                                                                 n %
;                                                                                                                 k ==
;                                                                                                                 any_result ==>
;                                                                                                                 (
;                                                                                                                   forall
;                                                                                                                     (any_result:
;                                                                                                                     Prims.int)
;                                                                                                                   .
;                                                                                                                     n -
;                                                                                                                     n %
;                                                                                                                     k ==
;                                                                                                                     any_result ==>
;                                                                                                                     (
;                                                                                                                       k >
;                                                                                                                       0 ==>
;                                                                                                                       k <>
;                                                                                                                       0
;                                                                                                                     ) /\
;                                                                                                                     (
;                                                                                                                       forall
;                                                                                                                         (any_result:
;                                                                                                                         Prims.pos)
;                                                                                                                       .
;                                                                                                                         k ==
;                                                                                                                         any_result ==>
;                                                                                                                         (
;                                                                                                                           forall
;                                                                                                                             (any_result:
;                                                                                                                             Prims.int)
;                                                                                                                           .
;                                                                                                                             m %
;                                                                                                                             k ==
;                                                                                                                             any_result ==>
;                                                                                                                             (
;                                                                                                                               forall
;                                                                                                                                 (any_result:
;                                                                                                                                 Prims.int)
;                                                                                                                               .
;                                                                                                                                 m -
;                                                                                                                                 m %
;                                                                                                                                 k ==
;                                                                                                                                 any_result ==>
;                                                                                                                                 (
;                                                                                                                                   forall
;                                                                                                                                     (any_result:
;                                                                                                                                     Prims.int)
;                                                                                                                                   .
;                                                                                                                                     n -
;                                                                                                                                     n %
;                                                                                                                                     k +
;                                                                                                                                     (m -
;                                                                                                                                     m %
;                                                                                                                                     k) ==
;                                                                                                                                     any_result ==>
;                                                                                                                                     (
;                                                                                                                                       forall
;                                                                                                                                         (any_result:
;                                                                                                                                         Prims.prop)
;                                                                                                                                       .
;                                                                                                                                         n +
;                                                                                                                                         m -
;                                                                                                                                         n %
;                                                                                                                                         k -
;                                                                                                                                         m %
;                                                                                                                                         k ==
;                                                                                                                                         n -
;                                                                                                                                         n %
;                                                                                                                                         k +
;                                                                                                                                         (m -
;                                                                                                                                         m %
;                                                                                                                                         k) ==
;                                                                                                                                         any_result ==>
;                                                                                                                                         n +
;                                                                                                                                         m -
;                                                                                                                                         n %
;                                                                                                                                         k -
;                                                                                                                                         m %
;                                                                                                                                         k ==
;                                                                                                                                         n -
;                                                                                                                                         n %
;                                                                                                                                         k +
;                                                                                                                                         (m -
;                                                                                                                                         m %
;                                                                                                                                         k) /\
;                                                                                                                                         (
;                                                                                                                                           forall
;                                                                                                                                             (pure_result:
;                                                                                                                                             Prims.unit)
;                                                                                                                                           .
;                                                                                                                                             n +
;                                                                                                                                             m -
;                                                                                                                                             n %
;                                                                                                                                             k -
;                                                                                                                                             m %
;                                                                                                                                             k ==
;                                                                                                                                             n -
;                                                                                                                                             n %
;                                                                                                                                             k +
;                                                                                                                                             (m -
;                                                                                                                                             m %
;                                                                                                                                             k) ==>
;                                                                                                                                             p
;                                                                                                                                               pure_result
; 
;                                                                                                                                         )
;                                                                                                                                     )
;                                                                                                                                 )
;                                                                                                                             )
;                                                                                                                         )
;                                                                                                                     )
;                                                                                                                 )
;                                                                                                             )
;                                                                                                         )
;                                                                                                     )
;                                                                                                 ))))
;                                                                                 ))))))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_sum_combine’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1199,2-1202,57)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1199,2-1202,57)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1199,2-1202,57)
               (=
                (Prims.op_Addition (Prims.op_Division @x0 @x2) (Prims.op_Division @x1 @x2))
                (Prims.op_Division
                 (Prims.op_Subtraction
                  (Prims.op_Addition @x0 (Prims.op_Subtraction @x1 (Prims.op_Modulus @x0 @x2)))
                  (Prims.op_Modulus @x1 @x2))
                 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1199,2-1202,57)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1199,2-1202,57)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1199,2-1202,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1199,2-1202,57)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1199,2-1199,23)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.UInt128.fst(1184,8-1184,66); use=FStar.UInt128.fst(1199,2-1199,23)
             (=
              (Prims.op_Star
               (Prims.op_Division
                (Prims.op_Addition
                 (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                 (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))
                @x2)
               @x2)
              (Prims.op_Addition
               (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
               (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1200,2-1200,18)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.UInt128.fst(1165,8-1165,58); use=FStar.UInt128.fst(1200,2-1200,18)
                (=
                 (Prims.op_Star
                  (Prims.op_Addition (Prims.op_Division @x0 @x2) (Prims.op_Division @x1 @x2))
                  @x2)
                 (Prims.op_Addition
                  (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                  (Prims.op_Subtraction @x1 (Prims.op_Modulus @x1 @x2)))))
               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1201,21-1201,22)
                 (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,21-1201,22)
                 (or
                  label_3
                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,21-1201,22)
                  (not (= @x2 (BoxInt 0)))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.pos)
                    ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                    (= @x2 @x6))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 Prims.int)
                       ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                       (= (Prims.op_Division @x0 @x2) @x7))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1201,29-1201,30)
                        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,29-1201,30)
                        (or
                         label_4
                         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,29-1201,30)
                         (not (= @x2 (BoxInt 0)))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.pos)
                           ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                           (= @x2 @x8))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.int)
                              ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                              (= (Prims.op_Division @x1 @x2) @x9))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.int)
                                 ;; def=FStar.UInt128.fst(1160,23-1201,31); use=FStar.UInt128.fst(1201,2-1201,31)
                                 (=
                                  (Prims.op_Addition
                                   (Prims.op_Division @x0 @x2)
                                   (Prims.op_Division @x1 @x2))
                                  @x10))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                (and
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1201,16-1201,31)
                                 (or
                                  label_5
                                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1201,16-1201,31)
                                  (>=
                                   (BoxInt_proj_0
                                    (Prims.op_Addition
                                     (Prims.op_Division @x0 @x2)
                                     (Prims.op_Division @x1 @x2)))
                                   (BoxInt_proj_0 (BoxInt 0))))
                                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1199,2-1202,57)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.nat)
                                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1199,2-1202,57)
                                     (=
                                      @x11
                                      (Prims.op_Addition
                                       (Prims.op_Division @x0 @x2)
                                       (Prims.op_Division @x1 @x2)))
                                     ;; def=FStar.UInt128.fst(1160,19-1201,31); use=FStar.UInt128.fst(1199,2-1202,57)
                                     (=
                                      (Prims.op_Addition
                                       (Prims.op_Division @x0 @x2)
                                       (Prims.op_Division @x1 @x2))
                                      @x11))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                    (and
                                     (implies
                                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1201,41-1201,42)
                                      (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,41-1201,42)
                                      (or
                                       label_6
                                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,41-1201,42)
                                       (not (= @x2 (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.pos)
                                         ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                         (= @x2 @x12))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 Prims.int)
                                            ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                            (= (Prims.op_Modulus @x0 @x2) @x13))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType @x14 Prims.int)
                                               ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                               (=
                                                (Prims.op_Subtraction @x0 (Prims.op_Modulus @x0 @x2))
                                                @x14))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                              (and
                                               (implies
                                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1201,53-1201,54)
                                                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,53-1201,54)
                                                (or
                                                 label_7
                                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,53-1201,54)
                                                 (not (= @x2 (BoxInt 0)))))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.pos)
                                                   ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                   (= @x2 @x15))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x16 Prims.int)
                                                      ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                      (= (Prims.op_Modulus @x1 @x2) @x16))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                     (forall ((@x17 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x17 Prims.int)
                                                         ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                         (=
                                                          (Prims.op_Subtraction
                                                           @x1
                                                           (Prims.op_Modulus @x1 @x2))
                                                          @x17))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                        (forall ((@x18 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x18 Prims.int)
                                                            ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                            (=
                                                             (Prims.op_Addition
                                                              (Prims.op_Subtraction
                                                               @x0
                                                               (Prims.op_Modulus @x0 @x2))
                                                              (Prims.op_Subtraction
                                                               @x1
                                                               (Prims.op_Modulus @x1 @x2)))
                                                             @x18))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                                           (and
                                                            (implies
                                                             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1201,59-1201,60)
                                                             (>
                                                              (BoxInt_proj_0 @x2)
                                                              (BoxInt_proj_0 (BoxInt 0)))
                                                             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,59-1201,60)
                                                             (or
                                                              label_8
                                                              ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1201,59-1201,60)
                                                              (not (= @x2 (BoxInt 0)))))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                            (forall ((@x19 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x19 Prims.pos)
                                                                ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                (= @x2 @x19))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                               (forall ((@x20 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x20 Prims.int)
                                                                   ;; def=FStar.UInt128.fst(1160,23-1201,61); use=FStar.UInt128.fst(1201,2-1201,61)
                                                                   (=
                                                                    (Prims.op_Division
                                                                     (Prims.op_Addition
                                                                      (Prims.op_Subtraction
                                                                       @x0
                                                                       (Prims.op_Modulus @x0 @x2))
                                                                      (Prims.op_Subtraction
                                                                       @x1
                                                                       (Prims.op_Modulus @x1 @x2)))
                                                                     @x2)
                                                                    @x20))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                  (and
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1201,32-1201,61)
                                                                   (or
                                                                    label_9
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1201,32-1201,61)
                                                                    (>=
                                                                     (BoxInt_proj_0
                                                                      (Prims.op_Division
                                                                       (Prims.op_Addition
                                                                        (Prims.op_Subtraction
                                                                         @x0
                                                                         (Prims.op_Modulus @x0 @x2))
                                                                        (Prims.op_Subtraction
                                                                         @x1
                                                                         (Prims.op_Modulus @x1 @x2)))
                                                                       @x2))
                                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                   (forall ((@x21 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x21 Prims.nat)
                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                       (=
                                                                        @x21
                                                                        (Prims.op_Division
                                                                         (Prims.op_Addition
                                                                          (Prims.op_Subtraction
                                                                           @x0
                                                                           (Prims.op_Modulus @x0 @x2))
                                                                          (Prims.op_Subtraction
                                                                           @x1
                                                                           (Prims.op_Modulus @x1 @x2)))
                                                                         @x2))
                                                                       ;; def=FStar.UInt128.fst(1160,21-1201,61); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                       (=
                                                                        (Prims.op_Division
                                                                         (Prims.op_Addition
                                                                          (Prims.op_Subtraction
                                                                           @x0
                                                                           (Prims.op_Modulus @x0 @x2))
                                                                          (Prims.op_Subtraction
                                                                           @x1
                                                                           (Prims.op_Modulus @x1 @x2)))
                                                                         @x2)
                                                                        @x21))
                                                                      ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1201,2-1201,15)
                                                                      (and
                                                                       ;; def=FStar.UInt128.fst(1161,18-1161,34); use=FStar.UInt128.fst(1201,2-1201,15)
                                                                       (or
                                                                        label_10
                                                                        ;; def=FStar.UInt128.fst(1161,18-1161,34); use=FStar.UInt128.fst(1201,2-1201,15)
                                                                        (=
                                                                         (Prims.op_Star
                                                                          (Prims.op_Addition
                                                                           (Prims.op_Division
                                                                            @x0
                                                                            @x2)
                                                                           (Prims.op_Division
                                                                            @x1
                                                                            @x2))
                                                                          @x2)
                                                                         (Prims.op_Star
                                                                          (Prims.op_Division
                                                                           (Prims.op_Addition
                                                                            (Prims.op_Subtraction
                                                                             @x0
                                                                             (Prims.op_Modulus
                                                                              @x0
                                                                              @x2))
                                                                            (Prims.op_Subtraction
                                                                             @x1
                                                                             (Prims.op_Modulus
                                                                              @x1
                                                                              @x2)))
                                                                           @x2)
                                                                          @x2)))
                                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1201,2-1201,15)
                                                                       (forall ((@x22 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x22 Prims.unit)
                                                                           ;; def=FStar.UInt128.fst(1162,17-1162,25); use=FStar.UInt128.fst(1201,2-1201,15)
                                                                           (=
                                                                            (Prims.op_Addition
                                                                             (Prims.op_Division
                                                                              @x0
                                                                              @x2)
                                                                             (Prims.op_Division
                                                                              @x1
                                                                              @x2))
                                                                            (Prims.op_Division
                                                                             (Prims.op_Addition
                                                                              (Prims.op_Subtraction
                                                                               @x0
                                                                               (Prims.op_Modulus
                                                                                @x0
                                                                                @x2))
                                                                              (Prims.op_Subtraction
                                                                               @x1
                                                                               (Prims.op_Modulus
                                                                                @x1
                                                                                @x2)))
                                                                             @x2)))
                                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                          (and
                                                                           (implies
                                                                            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1202,22-1202,23)
                                                                            (>
                                                                             (BoxInt_proj_0 @x2)
                                                                             (BoxInt_proj_0
                                                                              (BoxInt 0)))
                                                                            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,22-1202,23)
                                                                            (or
                                                                             label_11
                                                                             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,22-1202,23)
                                                                             (not (= @x2 (BoxInt 0)))))
                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                           (forall ((@x23 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x23
                                                                                Prims.pos)
                                                                               ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                               (= @x2 @x23))
                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                              (forall ((@x24 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x24
                                                                                   Prims.int)
                                                                                  ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                  (=
                                                                                   (Prims.op_Modulus
                                                                                    @x0
                                                                                    @x2)
                                                                                   @x24))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                 (forall
                                                                                   ((@x25 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x25
                                                                                      Prims.int)
                                                                                     ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                     (=
                                                                                      (Prims.op_Subtraction
                                                                                       (Prims.op_Addition
                                                                                        @x0
                                                                                        @x1)
                                                                                       (Prims.op_Modulus
                                                                                        @x0
                                                                                        @x2))
                                                                                      @x25))
                                                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                    (and
                                                                                     (implies
                                                                                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1202,30-1202,31)
                                                                                      (>
                                                                                       (BoxInt_proj_0
                                                                                        @x2)
                                                                                       (BoxInt_proj_0
                                                                                        (BoxInt 0)))
                                                                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,30-1202,31)
                                                                                      (or
                                                                                       label_12
                                                                                       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,30-1202,31)
                                                                                       (not
                                                                                        (=
                                                                                         @x2
                                                                                         (BoxInt 0)))))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                     (forall
                                                                                       ((@x26 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x26
                                                                                          Prims.pos)
                                                                                         ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                         (= @x2 @x26))
                                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                        (forall
                                                                                          ((@x27
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x27
                                                                                             Prims.int)
                                                                                            ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                            (=
                                                                                             (Prims.op_Modulus
                                                                                              @x1
                                                                                              @x2)
                                                                                             @x27))
                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                           (forall
                                                                                             ((@x28
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x28
                                                                                                Prims.int)
                                                                                               ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                               (=
                                                                                                (Prims.op_Subtraction
                                                                                                 (Prims.op_Subtraction
                                                                                                  (Prims.op_Addition
                                                                                                   @x0
                                                                                                   @x1)
                                                                                                  (Prims.op_Modulus
                                                                                                   @x0
                                                                                                   @x2))
                                                                                                 (Prims.op_Modulus
                                                                                                  @x1
                                                                                                  @x2))
                                                                                                @x28))
                                                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                              (and
                                                                                               (implies
                                                                                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1202,42-1202,43)
                                                                                                (>
                                                                                                 (BoxInt_proj_0
                                                                                                  @x2)
                                                                                                 (BoxInt_proj_0
                                                                                                  (BoxInt
                                                                                                   0)))
                                                                                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,42-1202,43)
                                                                                                (or
                                                                                                 label_13
                                                                                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,42-1202,43)
                                                                                                 (not
                                                                                                  (=
                                                                                                   @x2
                                                                                                   (BoxInt
                                                                                                    0)))))
                                                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                               (forall
                                                                                                 ((@x29
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x29
                                                                                                    Prims.pos)
                                                                                                   ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                   (=
                                                                                                    @x2
                                                                                                    @x29))
                                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                  (forall
                                                                                                    ((@x30
                                                                                                      Term))
                                                                                                   (! (implies
                                                                                                     (and
                                                                                                      (HasType
                                                                                                       @x30
                                                                                                       Prims.int)
                                                                                                      ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                      (=
                                                                                                       (Prims.op_Modulus
                                                                                                        @x0
                                                                                                        @x2)
                                                                                                       @x30))
                                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                     (forall
                                                                                                       ((@x31
                                                                                                         Term))
                                                                                                      (! (implies
                                                                                                        (and
                                                                                                         (HasType
                                                                                                          @x31
                                                                                                          Prims.int)
                                                                                                         ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                         (=
                                                                                                          (Prims.op_Subtraction
                                                                                                           @x0
                                                                                                           (Prims.op_Modulus
                                                                                                            @x0
                                                                                                            @x2))
                                                                                                          @x31))
                                                                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                        (and
                                                                                                         (implies
                                                                                                          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1202,54-1202,55)
                                                                                                          (>
                                                                                                           (BoxInt_proj_0
                                                                                                            @x2)
                                                                                                           (BoxInt_proj_0
                                                                                                            (BoxInt
                                                                                                             0)))
                                                                                                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,54-1202,55)
                                                                                                          (or
                                                                                                           label_14
                                                                                                           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1202,54-1202,55)
                                                                                                           (not
                                                                                                            (=
                                                                                                             @x2
                                                                                                             (BoxInt
                                                                                                              0)))))
                                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                         (forall
                                                                                                           ((@x32
                                                                                                             Term))
                                                                                                          (! (implies
                                                                                                            (and
                                                                                                             (HasType
                                                                                                              @x32
                                                                                                              Prims.pos)
                                                                                                             ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                             (=
                                                                                                              @x2
                                                                                                              @x32))
                                                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                            (forall
                                                                                                              ((@x33
                                                                                                                Term))
                                                                                                             (! (implies
                                                                                                               (and
                                                                                                                (HasType
                                                                                                                 @x33
                                                                                                                 Prims.int)
                                                                                                                ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                                (=
                                                                                                                 (Prims.op_Modulus
                                                                                                                  @x1
                                                                                                                  @x2)
                                                                                                                 @x33))
                                                                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                               (forall
                                                                                                                 ((@x34
                                                                                                                   Term))
                                                                                                                (! (implies
                                                                                                                  (and
                                                                                                                   (HasType
                                                                                                                    @x34
                                                                                                                    Prims.int)
                                                                                                                   ;; def=FStar.UInt128.fst(1199,2-1202,57); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                                   (=
                                                                                                                    (Prims.op_Subtraction
                                                                                                                     @x1
                                                                                                                     (Prims.op_Modulus
                                                                                                                      @x1
                                                                                                                      @x2))
                                                                                                                    @x34))
                                                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                                  (forall
                                                                                                                    ((@x35
                                                                                                                      Term))
                                                                                                                   (! (implies
                                                                                                                     (and
                                                                                                                      (HasType
                                                                                                                       @x35
                                                                                                                       Prims.int)
                                                                                                                      ;; def=Prims.fst(160,48-160,49); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                                      (=
                                                                                                                       (Prims.op_Addition
                                                                                                                        (Prims.op_Subtraction
                                                                                                                         @x0
                                                                                                                         (Prims.op_Modulus
                                                                                                                          @x0
                                                                                                                          @x2))
                                                                                                                        (Prims.op_Subtraction
                                                                                                                         @x1
                                                                                                                         (Prims.op_Modulus
                                                                                                                          @x1
                                                                                                                          @x2)))
                                                                                                                       @x35))
                                                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                                     (forall
                                                                                                                       ((@x36
                                                                                                                         Term))
                                                                                                                      (! (implies
                                                                                                                        (and
                                                                                                                         (HasType
                                                                                                                          @x36
                                                                                                                          Prims.prop)
                                                                                                                         ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(1199,2-1202,57)
                                                                                                                         (=
                                                                                                                          (Prims.eq2
                                                                                                                           U_zero
                                                                                                                           Prims.int
                                                                                                                           (Prims.op_Subtraction
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             (Prims.op_Addition
                                                                                                                              @x0
                                                                                                                              @x1)
                                                                                                                             (Prims.op_Modulus
                                                                                                                              @x0
                                                                                                                              @x2))
                                                                                                                            (Prims.op_Modulus
                                                                                                                             @x1
                                                                                                                             @x2))
                                                                                                                           (Prims.op_Addition
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             @x0
                                                                                                                             (Prims.op_Modulus
                                                                                                                              @x0
                                                                                                                              @x2))
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             @x1
                                                                                                                             (Prims.op_Modulus
                                                                                                                              @x1
                                                                                                                              @x2))))
                                                                                                                          @x36))
                                                                                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                        (and
                                                                                                                         ;; def=FStar.UInt128.fst(1202,9-1202,57); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                         (or
                                                                                                                          label_15
                                                                                                                          ;; def=FStar.UInt128.fst(1202,9-1202,57); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                          (=
                                                                                                                           (Prims.op_Subtraction
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             (Prims.op_Addition
                                                                                                                              @x0
                                                                                                                              @x1)
                                                                                                                             (Prims.op_Modulus
                                                                                                                              @x0
                                                                                                                              @x2))
                                                                                                                            (Prims.op_Modulus
                                                                                                                             @x1
                                                                                                                             @x2))
                                                                                                                           (Prims.op_Addition
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             @x0
                                                                                                                             (Prims.op_Modulus
                                                                                                                              @x0
                                                                                                                              @x2))
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             @x1
                                                                                                                             (Prims.op_Modulus
                                                                                                                              @x1
                                                                                                                              @x2)))))
                                                                                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                         (forall
                                                                                                                           ((@x37
                                                                                                                             Term))
                                                                                                                          (! (implies
                                                                                                                            (and
                                                                                                                             (HasType
                                                                                                                              @x37
                                                                                                                              Prims.unit)
                                                                                                                             ;; def=FStar.UInt128.fst(1202,9-1202,57); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                             (=
                                                                                                                              (Prims.op_Subtraction
                                                                                                                               (Prims.op_Subtraction
                                                                                                                                (Prims.op_Addition
                                                                                                                                 @x0
                                                                                                                                 @x1)
                                                                                                                                (Prims.op_Modulus
                                                                                                                                 @x0
                                                                                                                                 @x2))
                                                                                                                               (Prims.op_Modulus
                                                                                                                                @x1
                                                                                                                                @x2))
                                                                                                                              (Prims.op_Addition
                                                                                                                               (Prims.op_Subtraction
                                                                                                                                @x0
                                                                                                                                (Prims.op_Modulus
                                                                                                                                 @x0
                                                                                                                                 @x2))
                                                                                                                               (Prims.op_Subtraction
                                                                                                                                @x1
                                                                                                                                (Prims.op_Modulus
                                                                                                                                 @x1
                                                                                                                                 @x2)))))
                                                                                                                            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                            (Valid
                                                                                                                             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1202,2-1202,8)
                                                                                                                             (ApplyTT
                                                                                                                              @x3
                                                                                                                              @x37)))
                                                                                                                           :qid
                                                                                                                            @query.36))))
                                                                                                                       :qid
                                                                                                                        @query.35)))
                                                                                                                    :qid
                                                                                                                     @query.34)))
                                                                                                                 :qid
                                                                                                                  @query.33)))
                                                                                                              :qid
                                                                                                               @query.32)))
                                                                                                           :qid
                                                                                                            @query.31))))
                                                                                                       :qid
                                                                                                        @query.30)))
                                                                                                    :qid
                                                                                                     @query.29)))
                                                                                                 :qid
                                                                                                  @query.28))))
                                                                                             :qid
                                                                                              @query.27)))
                                                                                          :qid
                                                                                           @query.26)))
                                                                                       :qid
                                                                                        @query.25))))
                                                                                   :qid @query.24)))
                                                                                :qid @query.23)))
                                                                             :qid @query.22))))
                                                                         :qid @query.21))))
                                                                     :qid @query.20))))
                                                                 :qid @query.19)))
                                                              :qid @query.18))))
                                                          :qid @query.17)))
                                                       :qid @query.16)))
                                                    :qid @query.15)))
                                                 :qid @query.14))))
                                             :qid @query.13)))
                                          :qid @query.12)))
                                       :qid @query.11))))
                                   :qid @query.10))))
                               :qid @query.9)))
                            :qid @query.8)))
                         :qid @query.7))))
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

; QUERY ID: (FStar.UInt128.div_sum_combine, 2)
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

; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (k > 0 ==> k <> 0) /\
;   (forall (any_result: Prims.pos).
;       k == any_result ==>
;       (forall (any_result: Prims.int).
;           a / k == any_result ==>
;           (k > 0 ==> k <> 0) /\
;           (forall (any_result: Prims.pos).
;               k == any_result ==>
;               (forall (any_result: Prims.int).
;                   a % k == any_result ==>
;                   (forall (any_result: Prims.int).
;                       b + a % k == any_result ==>
;                       (k > 0 ==> k <> 0) /\
;                       (forall (any_result: Prims.pos).
;                           k == any_result ==>
;                           (forall (any_result: Prims.int).
;                               (b + a % k) / k == any_result ==>
;                               (forall (any_result: Prims.int).
;                                   a / k + (b + a % k) / k == any_result ==> k > 0 ==> k <> 0))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.sum_shift_carry’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(1205,0-1206,46); use=FStar.UInt128.fst(1205,0-1206,46)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1206,8-1206,46)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1206,13-1206,14)
        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,13-1206,14)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,13-1206,14)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
           (= @x2 @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.int)
              ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
              (= (Prims.op_Division @x0 @x2) @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1206,8-1206,46)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1206,24-1206,25)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,24-1206,25)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,24-1206,25)
                (not (= @x2 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.pos)
                  ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
                  (= @x2 @x6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.int)
                     ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
                     (= (Prims.op_Modulus @x0 @x2) @x7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.int)
                        ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
                        (= (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2)) @x8))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1206,8-1206,46)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1206,29-1206,30)
                         (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,29-1206,30)
                         (or
                          label_3
                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,29-1206,30)
                          (not (= @x2 (BoxInt 0)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 Prims.pos)
                            ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
                            (= @x2 @x9))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.int)
                               ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1206,8-1206,46)
                               (=
                                (Prims.op_Division
                                 (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2))
                                 @x2)
                                @x10))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1206,8-1206,46)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 Prims.int)
                                  ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(1206,8-1206,46)
                                  (=
                                   (Prims.op_Addition
                                    (Prims.op_Division @x0 @x2)
                                    (Prims.op_Division
                                     (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2))
                                     @x2))
                                   @x11)
                                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1206,44-1206,45)
                                  (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,44-1206,45)
                                 (or
                                  label_4
                                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1206,44-1206,45)
                                  (not (= @x2 (BoxInt 0)))))
                                :qid @query.8)))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.sum_shift_carry, 1)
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (k: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a / k + (b + a % k) / k == (a + b) / k ==> p pure_result) ==>
;     (k > 0 ==> k <> 0) /\
;     (forall (any_result: Prims.pos).
;         k == any_result ==>
;         (forall (any_result: Prims.int).
;             a % k == any_result ==>
;             (forall (any_result: Prims.int).
;                 b + a % k == any_result ==>
;                 b + a % k >= 0 /\
;                 (forall (return_val: Prims.nat).
;                     return_val == b + a % k ==>
;                     b + a % k == return_val ==>
;                     (forall (pure_result: Prims.unit).
;                         a / k + (b + a % k) / k == (a + (b + a % k - a % k) - (b + a % k) % k) / k ==>
;                         (forall (pure_result: Prims.unit).
;                             (b + a % k) % k == (b + a) % k ==>
;                             (forall (pure_result: Prims.unit).
;                                 (a + b) / k = (a + b - (a + b) % k) / k ==> p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sum_shift_carry’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1208,2-1212,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1208,2-1212,29)
              (or
               label_2
               ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1208,2-1212,29)
               (=
                (Prims.op_Addition
                 (Prims.op_Division @x0 @x2)
                 (Prims.op_Division (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2)) @x2))
                (Prims.op_Division (Prims.op_Addition @x0 @x1) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1208,2-1212,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1208,2-1212,29)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1208,2-1212,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1208,2-1212,29)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1208,2-1212,29)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1208,25-1208,26)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1208,25-1208,26)
           (or
            label_3
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1208,25-1208,26)
            (not (= @x2 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1208,2-1212,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.UInt128.fst(1208,2-1212,29); use=FStar.UInt128.fst(1208,2-1212,29)
              (= @x2 @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1208,2-1212,29)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.UInt128.fst(1208,2-1212,29); use=FStar.UInt128.fst(1208,2-1212,29)
                 (= (Prims.op_Modulus @x0 @x2) @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1208,2-1212,29)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.int)
                    ;; def=FStar.UInt128.fst(1195,33-1208,27); use=FStar.UInt128.fst(1208,2-1208,27)
                    (= (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2)) @x6))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1208,2-1212,29)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1208,20-1208,27)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1208,20-1208,27)
                     (>=
                      (BoxInt_proj_0 (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2)))
                      (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1208,2-1212,29)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.nat)
                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1208,2-1212,29)
                        (= @x7 (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2)))
                        ;; def=FStar.UInt128.fst(1195,31-1208,27); use=FStar.UInt128.fst(1208,2-1212,29)
                        (= (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2)) @x7))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1208,2-1208,17)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.unit)
                           ;; def=FStar.UInt128.fst(1196,8-1196,56); use=FStar.UInt128.fst(1208,2-1208,17)
                           (=
                            (Prims.op_Addition
                             (Prims.op_Division @x0 @x2)
                             (Prims.op_Division
                              (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2))
                              @x2))
                            (Prims.op_Division
                             (Prims.op_Subtraction
                              (Prims.op_Addition
                               @x0
                               (Prims.op_Subtraction
                                (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2))
                                (Prims.op_Modulus @x0 @x2)))
                              (Prims.op_Modulus
                               (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2))
                               @x2))
                             @x2)))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1211,2-1211,18)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.unit)
                              ;; def=FStar.UInt128.fst(1104,8-1104,40); use=FStar.UInt128.fst(1211,2-1211,18)
                              (=
                               (Prims.op_Modulus
                                (Prims.op_Addition @x1 (Prims.op_Modulus @x0 @x2))
                                @x2)
                               (Prims.op_Modulus (Prims.op_Addition @x1 @x0) @x2)))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1212,7-1212,21)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.unit)
                                 ;; def=FStar.Math.Lemmas.fsti(244,2-244,29); use=FStar.UInt128.fst(1212,7-1212,21)
                                 (=
                                  (Prims.op_Division (Prims.op_Addition @x0 @x1) @x2)
                                  (Prims.op_Division
                                   (Prims.op_Subtraction
                                    (Prims.op_Addition @x0 @x1)
                                    (Prims.op_Modulus (Prims.op_Addition @x0 @x1) @x2))
                                   @x2)))
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1212,7-1212,21)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1212,7-1212,21)
                                 (ApplyTT @x3 @x10)))
                               :qid @query.9)))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.sum_shift_carry, 2)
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

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 64 == FStar.UInt128.mul_wide_high x y ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 64 ==
;           FStar.UInt128.phh x y +
;           (FStar.UInt128.plh x y + FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) / Prims.pow2 32 ==>
;           FStar.UInt128.phl x y + FStar.UInt128.pll_h x y >= 0 /\
;           (forall (return_val: Prims.nat).
;               return_val == FStar.UInt128.phl x y + FStar.UInt128.pll_h x y ==>
;               (FStar.UInt.size (FStar.UInt128.plh x y) 64 /\
;                 FStar.UInt128.plh x y < Prims.pow2 64 - Prims.pow2 32 - 1 ==>
;                 FStar.UInt128.plh x y >= 0) /\
;               (forall (return_val: Prims.nat).
;                   return_val == FStar.UInt128.plh x y ==>
;                   (forall (pure_result: Prims.unit).
;                       (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) / Prims.pow2 32 +
;                       (FStar.UInt128.plh x y +
;                         (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y) % Prims.pow2 32) /
;                       Prims.pow2 32 ==
;                       (FStar.UInt128.phl x y + FStar.UInt128.pll_h x y + FStar.UInt128.plh x y) /
;                       Prims.pow2 32 ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_wide_high_ok’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(1217,2-1218,59); use=FStar.UInt128.fst(1217,2-1218,59)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1217,2-1218,59)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1216,31-1216,38)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1217,2-1218,59)
           (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1217,2-1218,59)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.UInt128.fst(1216,8-1216,60); use=FStar.UInt128.fst(1217,2-1218,59)
               (or
                label_3
                ;; def=FStar.UInt128.fst(1216,8-1216,60); use=FStar.UInt128.fst(1217,2-1218,59)
                (=
                 (Prims.op_Division
                  (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                  (Prims.pow2 (BoxInt 64)))
                 (FStar.UInt128.mul_wide_high @x0 @x1))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1217,2-1218,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1217,2-1218,59)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1217,2-1218,59)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1217,2-1218,59)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1217,2-1217,21)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.UInt128.fst(1139,8-1139,94); use=FStar.UInt128.fst(1217,2-1217,21)
              (=
               (Prims.op_Division
                (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (Prims.pow2 (BoxInt 64)))
               (Prims.op_Addition
                (FStar.UInt128.phh @x0 @x1)
                (Prims.op_Division
                 (Prims.op_Addition
                  (Prims.op_Addition (FStar.UInt128.plh @x0 @x1) (FStar.UInt128.phl @x0 @x1))
                  (FStar.UInt128.pll_h @x0 @x1))
                 (Prims.pow2 (BoxInt 32))))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1217,2-1218,59)
             (and
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1218,18-1218,39)
              (or
               label_4
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1218,18-1218,39)
               (>=
                (BoxInt_proj_0
                 (Prims.op_Addition (FStar.UInt128.phl @x0 @x1) (FStar.UInt128.pll_h @x0 @x1)))
                (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1217,2-1218,59)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1217,2-1218,59)
                  (=
                   @x4
                   (Prims.op_Addition (FStar.UInt128.phl @x0 @x1) (FStar.UInt128.pll_h @x0 @x1))))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1217,2-1218,59)
                 (and
                  (implies
                   ;; def=FStar.UInt128.fst(996,40-996,65); use=FStar.UInt128.fst(1218,41-1218,44)
                   (and
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1218,40-1218,49)
                    (Valid
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1218,40-1218,49)
                     (FStar.UInt.size (FStar.UInt128.plh @x0 @x1) (BoxInt 64)))
                    ;; def=FStar.UInt128.fst(996,40-996,65); use=FStar.UInt128.fst(1218,40-1218,49)
                    (<
                     (BoxInt_proj_0 (FStar.UInt128.plh @x0 @x1))
                     (BoxInt_proj_0
                      (Prims.op_Subtraction
                       (Prims.op_Subtraction (Prims.pow2 (BoxInt 64)) (Prims.pow2 (BoxInt 32)))
                       (BoxInt 1)))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1218,40-1218,49)
                   (or
                    label_5
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1218,40-1218,49)
                    (>= (BoxInt_proj_0 (FStar.UInt128.plh @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1217,2-1218,59)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.nat)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1217,2-1218,59)
                      (= @x5 (FStar.UInt128.plh @x0 @x1)))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1218,2-1218,17)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.UInt128.fst(1206,8-1206,46); use=FStar.UInt128.fst(1218,2-1218,17)
                         (=
                          (Prims.op_Addition
                           (Prims.op_Division
                            (Prims.op_Addition
                             (FStar.UInt128.phl @x0 @x1)
                             (FStar.UInt128.pll_h @x0 @x1))
                            (Prims.pow2 (BoxInt 32)))
                           (Prims.op_Division
                            (Prims.op_Addition
                             (FStar.UInt128.plh @x0 @x1)
                             (Prims.op_Modulus
                              (Prims.op_Addition
                               (FStar.UInt128.phl @x0 @x1)
                               (FStar.UInt128.pll_h @x0 @x1))
                              (Prims.pow2 (BoxInt 32))))
                            (Prims.pow2 (BoxInt 32))))
                          (Prims.op_Division
                           (Prims.op_Addition
                            (Prims.op_Addition
                             (FStar.UInt128.phl @x0 @x1)
                             (FStar.UInt128.pll_h @x0 @x1))
                            (FStar.UInt128.plh @x0 @x1))
                           (Prims.pow2 (BoxInt 32)))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1218,2-1218,17)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1218,2-1218,17)
                         (ApplyTT @x2 @x6)))
                       :qid @query.7)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.4)))
         :qid @query.2))))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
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

; QUERY ID: (FStar.UInt128.mul_wide_high_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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

; Encoding query formula : forall (n: Prims.pos) (x: FStar.UInt.uint_t n) (y: FStar.UInt.uint_t n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: Prims.pos).
;               Prims.pow2 n == any_result ==>
;               (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;               (forall (return_val: Prims.nonzero).
;                   return_val == Prims.pow2 n ==>
;                   Prims.pow2 n == return_val ==>
;                   (forall (any_result: Prims.int).
;                       x * y / Prims.pow2 n == any_result ==> n > 0 ==> n >= 0))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). x * y / Prims.pow2 n < Prims.pow2 n ==> p pure_result) ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (n > 0 ==> n >= 0) /\
;           (forall (any_result: Prims.pos).
;               n == any_result ==>
;               (forall (pure_result: Prims.unit).
;                   Prims.pow2 n * Prims.pow2 n = Prims.pow2 (n + n) ==>
;                   (FStar.UInt.size x n ==> x >= 0) /\
;                   (forall (any_result: FStar.UInt.uint_t n).
;                       x == any_result ==>
;                       (FStar.UInt.size y n ==> y >= 0) /\
;                       (forall (any_result: FStar.UInt.uint_t n).
;                           y == any_result ==>
;                           (n > 0 ==> n >= 0) /\
;                           (forall (any_result: Prims.pos).
;                               n == any_result ==>
;                               (forall (any_result: Prims.pos).
;                                   Prims.pow2 n == any_result ==>
;                                   x < Prims.pow2 n /\ y < Prims.pow2 n /\
;                                   (forall (pure_result: Prims.unit).
;                                       x * y <= Prims.pow2 n * Prims.pow2 n - 2 * Prims.pow2 n + 1 ==>
;                                       n + n >= 0 /\
;                                       (forall (return_val: Prims.nat).
;                                           return_val == n + n ==>
;                                           FStar.UInt.size (x * y) (n + n) /\
;                                           (forall (return_val: FStar.UInt.uint_t (n + n)).
;                                               return_val == x * y ==>
;                                               (n > 0 ==> n >= 0 /\ n <= n + n) /\
;                                               (forall (any_result: Prims.pos).
;                                                   n == any_result ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       x * y / Prims.pow2 n < Prims.pow2 (n + n - n) ==>
;                                                       p pure_result)))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let product_div_bound’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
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
      (and
       ;; def=FStar.UInt128.fst(1223,2-1225,33); use=FStar.UInt128.fst(1223,2-1225,33)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,2-1225,33)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1222,22-1222,23)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,2-1225,33)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(1223,2-1225,33)
               (= @x0 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.pos)
                  ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(1223,2-1225,33)
                  (= (Prims.pow2 @x0) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,2-1225,33)
                   (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1222,17-1222,23)
                   (or
                    label_2
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(1223,2-1225,33)
                    (not (= (Prims.pow2 @x0) (BoxInt 0)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1223,2-1225,33)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.nonzero)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1223,2-1225,33)
                      (= @x6 (Prims.pow2 @x0))
                      ;; def=FStar.UInt128.fst(1222,8-1222,33); use=FStar.UInt128.fst(1223,2-1225,33)
                      (= (Prims.pow2 @x0) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.int)
                         ;; def=FStar.UInt128.fst(1222,8-1222,33); use=FStar.UInt128.fst(1223,2-1225,33)
                         (= (Prims.op_Division (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)) @x7)
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,2-1225,33)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1222,31-1222,32)
                        (or
                         label_3
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,2-1225,33)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1223,2-1225,33)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 Prims.unit))
               ;; def=FStar.UInt128.fst(1222,8-1222,33); use=FStar.UInt128.fst(1223,2-1225,33)
               (or
                label_5
                ;; def=FStar.UInt128.fst(1222,8-1222,33); use=FStar.UInt128.fst(1223,2-1225,33)
                (<
                 (BoxInt_proj_0 (Prims.op_Division (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)))
                 (BoxInt_proj_0 (Prims.pow2 @x0)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1223,2-1225,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1223,2-1225,33)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1223,2-1225,33)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1223,2-1225,33)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,17-1223,18)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,17-1223,18)
            (or
             label_6
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,17-1223,18)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.Math.Lemmas.fsti(154,15-154,16); use=FStar.UInt128.fst(1223,2-1225,33)
               (= @x0 @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,19-1223,20)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,19-1223,20)
                (or
                 label_7
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,19-1223,20)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.pos)
                   ;; def=FStar.Math.Lemmas.fsti(154,24-154,25); use=FStar.UInt128.fst(1223,2-1225,33)
                   (= @x0 @x5))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1223,7-1223,16)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(1223,7-1223,16)
                      (=
                       (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x0))
                       (Prims.pow2 (Prims.op_Addition @x0 @x0))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                     (and
                      (implies
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1224,16-1224,17)
                       (Valid
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1224,16-1224,17)
                        (FStar.UInt.size @x1 @x0))
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1224,16-1224,17)
                       (or
                        label_8
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1224,16-1224,17)
                        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (FStar.UInt.uint_t @x0))
                          ;; def=FStar.UInt128.fst(939,19-1221,33); use=FStar.UInt128.fst(1223,2-1225,33)
                          (= @x1 @x7))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                         (and
                          (implies
                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1224,18-1224,19)
                           (Valid
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1224,18-1224,19)
                            (FStar.UInt.size @x2 @x0))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1224,18-1224,19)
                           (or
                            label_9
                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1224,18-1224,19)
                            (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 (FStar.UInt.uint_t @x0))
                              ;; def=FStar.UInt128.fst(939,21-1221,35); use=FStar.UInt128.fst(1223,2-1225,33)
                              (= @x2 @x8))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                             (and
                              (implies
                               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1224,26-1224,27)
                               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1224,26-1224,27)
                               (or
                                label_10
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1224,26-1224,27)
                                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.pos)
                                  ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(1223,2-1225,33)
                                  (= @x0 @x9))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Prims.pos)
                                     ;; def=FStar.UInt128.fst(939,29-1224,28); use=FStar.UInt128.fst(1223,2-1225,33)
                                     (= (Prims.pow2 @x0) @x10))
                                    ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1224,2-1224,15)
                                    (and
                                     ;; def=FStar.UInt128.fst(940,19-940,24); use=FStar.UInt128.fst(1224,2-1224,15)
                                     (or
                                      label_11
                                      ;; def=FStar.UInt128.fst(940,19-940,24); use=FStar.UInt128.fst(1224,2-1224,15)
                                      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 @x0))))
                                     ;; def=FStar.UInt128.fst(940,28-940,33); use=FStar.UInt128.fst(1224,2-1224,15)
                                     (or
                                      label_12
                                      ;; def=FStar.UInt128.fst(940,28-940,33); use=FStar.UInt128.fst(1224,2-1224,15)
                                      (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (Prims.pow2 @x0))))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1224,2-1224,15)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 Prims.unit)
                                         ;; def=FStar.UInt128.fst(941,17-941,41); use=FStar.UInt128.fst(1224,2-1224,15)
                                         (<=
                                          (BoxInt_proj_0 (Prims.op_Star @x1 @x2))
                                          (BoxInt_proj_0
                                           (Prims.op_Addition
                                            (Prims.op_Subtraction
                                             (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x0))
                                             (Prims.op_Star (BoxInt 2) (Prims.pow2 @x0)))
                                            (BoxInt 1)))))
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                                        (and
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1225,18-1225,23)
                                         (or
                                          label_13
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1225,18-1225,23)
                                          (>=
                                           (BoxInt_proj_0 (Prims.op_Addition @x0 @x0))
                                           (BoxInt_proj_0 (BoxInt 0))))
                                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1223,2-1225,33)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 Prims.nat)
                                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1223,2-1225,33)
                                             (= @x12 (Prims.op_Addition @x0 @x0)))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                                            (and
                                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1225,24-1225,31)
                                             (or
                                              label_14
                                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1225,24-1225,31)
                                              (Valid
                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(1225,24-1225,31)
                                               (FStar.UInt.size
                                                (Prims.op_Star @x1 @x2)
                                                (Prims.op_Addition @x0 @x0))))
                                             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1223,2-1225,33)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x13
                                                  (FStar.UInt.uint_t (Prims.op_Addition @x0 @x0)))
                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1223,2-1225,33)
                                                 (= @x13 (Prims.op_Star @x1 @x2)))
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1223,2-1225,33)
                                                (and
                                                 (implies
                                                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1225,32-1225,33)
                                                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                                  ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(1225,32-1225,33)
                                                  (and
                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1225,32-1225,33)
                                                   (or
                                                    label_15
                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1225,32-1225,33)
                                                    (>=
                                                     (BoxInt_proj_0 @x0)
                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                   ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(1225,32-1225,33)
                                                   (or
                                                    label_16
                                                    ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(1225,32-1225,33)
                                                    (<=
                                                     (BoxInt_proj_0 @x0)
                                                     (BoxInt_proj_0 (Prims.op_Addition @x0 @x0))))))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(1223,2-1225,33)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x14 Prims.pos)
                                                     ;; def=FStar.UInt128.fst(546,41-1221,25); use=FStar.UInt128.fst(1223,2-1225,33)
                                                     (= @x0 @x14))
                                                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1225,2-1225,16)
                                                    (forall ((@x15 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x15 Prims.unit)
                                                        ;; def=FStar.UInt128.fst(547,8-547,35); use=FStar.UInt128.fst(1225,2-1225,16)
                                                        (<
                                                         (BoxInt_proj_0
                                                          (Prims.op_Division
                                                           (Prims.op_Star @x1 @x2)
                                                           (Prims.pow2 @x0)))
                                                         (BoxInt_proj_0
                                                          (Prims.pow2
                                                           (Prims.op_Subtraction
                                                            (Prims.op_Addition @x0 @x0)
                                                            @x0)))))
                                                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1225,2-1225,16)
                                                       (Valid
                                                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1225,2-1225,16)
                                                        (ApplyTT @x3 @x15)))
                                                      :qid @query.19)))
                                                   :qid @query.18))))
                                               :qid @query.17))))
                                           :qid @query.16))))
                                       :qid @query.15))))
                                   :qid @query.14)))
                                :qid @query.13))))
                            :qid @query.12))))
                        :qid @query.11))))
                    :qid @query.10)))
                 :qid @query.9))))
             :qid @query.8))))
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

; QUERY ID: (FStar.UInt128.product_div_bound, 1)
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
;   (forall (x: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let product_div_bound’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,2-1225,33)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1221,49-1221,50)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,2-1225,33)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(1223,2-1225,33)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1221,49-1221,50)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1223,2-1225,33)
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

; QUERY ID: (FStar.UInt128.product_div_bound, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.BitVector.logand_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logand_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.BitVector.shift_left_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.shift_right_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.zero_vec (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple4
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_d (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple4
 (Universe Universe Universe Universe Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple4@tok (Universe Universe Universe Universe) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.add_mod (Term Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.logand (Term Term Term) Term)
(declare-fun FStar.UInt.shift_left (Term Term Term) Term)
(declare-fun FStar.UInt.shift_right (Term Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
(declare-fun FStar.UInt128.__proj__Mkuint128__item__high (Term) Term)
(declare-fun FStar.UInt128.__proj__Mkuint128__item__low (Term) Term)
(declare-fun FStar.UInt128.mul_wide_impl (Term Term) Term)
(declare-fun FStar.UInt128.mul_wide_impl_t_ (Term Term) Term)
(declare-fun FStar.UInt128.u32_32 (Dummy_sort) Term)
(declare-fun FStar.UInt128.u32_combine_ (Term Term) Term)
(declare-fun FStar.UInt128.u64_l32_mask (Dummy_sort) Term)
(declare-fun FStar.UInt128.u64_mod_32 (Term) Term)
(declare-fun FStar.UInt128.v (Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.UInt64.add (Term Term) Term)
(declare-fun FStar.UInt64.add_mod (Term Term) Term)
(declare-fun FStar.UInt64.logand (Term Term) Term)
(declare-fun FStar.UInt64.mul (Term Term) Term)
(declare-fun FStar.UInt64.shift_left (Term Term) Term)
(declare-fun FStar.UInt64.shift_right (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 (Term Term) Term)
(declare-fun Tm_refine_2d98f2f5de361516da3dbd9f556509e2 (Term Term) Term)
(declare-fun Tm_refine_30f3f52e40a256858476847156634935 (Term Term) Term)
(declare-fun Tm_refine_34425c23b534b8a294f8f063dd9faa4b (Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5 () Term)
(declare-fun Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb (Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_6ccf0869e6825997ab860bb25791c11f (Term Term) Term)
(declare-fun Tm_refine_795236a93a1d1200a603d7e92803ab81 (Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 (Term) Term)
(declare-fun Tm_refine_aaf4b91bb4948fc3363936261905af19 (Term Term) Term)
(declare-fun Tm_refine_abdf9dfe68d7634503222a934e1ba5a5 () Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_bc552b2c624e2add758b3ac761c0c563 (Term Term) Term)
(declare-fun Tm_refine_c0ec47abc53a2509e744dad22ccf8191 (Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 (Term Term) Term)
(declare-fun Tm_refine_ebf0af240d826e12ec6c1570ad81631c (Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple4 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 172)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple4
    (FStar.Pervasives.Native.Mktuple4_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_4 __@x0)))))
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
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.from_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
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
; Assumption: FStar.Pervasives.Native.tuple4__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x4 (Tm_type @u0))
        (HasType @x5 (Tm_type @u1))
        (HasType @x6 (Tm_type @u2))
        (HasType @x7 (Tm_type @u3))
        (Valid (Prims.hasEq @u0 @x4))
        (Valid (Prims.hasEq @u1 @x5))
        (Valid (Prims.hasEq @u2 @x6))
        (Valid (Prims.hasEq @u3 @x7)))
       (Valid
        (Prims.hasEq
         (U_max (U_max (U_max @u0 @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max (U_max @u0 @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
      :qid assumption_FStar.Pervasives.Native.tuple4__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple4__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple4__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     172
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple4))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (= 165 (Term_constr_id (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple4))
  :named constructor_distinct_FStar.Pervasives.Native.tuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (HasTypeFuel @u0 @x13 (Tm_type @u1))
      (HasTypeFuel @u0 @x14 (Tm_type @u2))
      (HasTypeFuel @u0 @x15 (Tm_type @u3))
      (HasTypeFuel @u0 @x16 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x13)
      (HasTypeFuel @u0 @x10 @x14)
      (HasTypeFuel @u0 @x11 @x15)
      (HasTypeFuel @u0 @x12 @x16)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple4))
  :named data_elim_FStar.Pervasives.Native.Mktuple4))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
   (! (implies
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (Tm_type @u2))
      (HasTypeFuel @u0 @x7 (Tm_type @u3))
      (HasTypeFuel @u0 @x8 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x5)
      (HasTypeFuel @u0 @x10 @x6)
      (HasTypeFuel @u0 @x11 @x7)
      (HasTypeFuel @u0 @x12 @x8))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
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
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Equation for FStar.UInt128.mul_wide_impl
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1045,4-1045,17); use=FStar.UInt128.fst(1045,4-1045,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.mul_wide_impl @x0 @x1)
     (let ((@lb2 (FStar.UInt128.mul_wide_impl_t_ @x0 @x1)))
      (FStar.UInt128.Mkuint128
       (FStar.UInt128.u32_combine_
        (FStar.UInt64.add
         (FStar.UInt64.mul
          (FStar.Pervasives.Native.Mktuple4_@_1 @lb2)
          (FStar.UInt64.shift_right @x1 (FStar.UInt128.u32_32 Dummy_value)))
         (FStar.UInt128.u64_mod_32 (FStar.Pervasives.Native.Mktuple4_@_4 @lb2)))
        (FStar.Pervasives.Native.Mktuple4_@_2 @lb2))
       (FStar.UInt64.add_mod
        (FStar.UInt64.add
         (FStar.UInt64.mul
          (FStar.Pervasives.Native.Mktuple4_@_3 @lb2)
          (FStar.UInt64.shift_right @x1 (FStar.UInt128.u32_32 Dummy_value)))
         (FStar.UInt64.shift_right
          (FStar.Pervasives.Native.Mktuple4_@_4 @lb2)
          (FStar.UInt128.u32_32 Dummy_value)))
        (FStar.UInt64.shift_right
         (FStar.UInt64.add
          (FStar.UInt64.mul
           (FStar.Pervasives.Native.Mktuple4_@_1 @lb2)
           (FStar.UInt64.shift_right @x1 (FStar.UInt128.u32_32 Dummy_value)))
          (FStar.UInt128.u64_mod_32 (FStar.Pervasives.Native.Mktuple4_@_4 @lb2)))
         (FStar.UInt128.u32_32 Dummy_value))))))
    :pattern ((FStar.UInt128.mul_wide_impl @x0 @x1))
    :qid equation_FStar.UInt128.mul_wide_impl))
  :named equation_FStar.UInt128.mul_wide_impl))
; Equation for FStar.UInt128.mul_wide_impl_t'
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl_t'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1016,4-1016,20); use=FStar.UInt128.fst(1016,4-1016,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.mul_wide_impl_t_ @x0 @x1)
     (FStar.Pervasives.Native.Mktuple4
      U_zero
      U_zero
      U_zero
      U_zero
      (FStar.UInt64.t Dummy_value)
      (FStar.UInt64.t Dummy_value)
      (FStar.UInt64.t Dummy_value)
      (FStar.UInt64.t Dummy_value)
      (FStar.UInt128.u64_mod_32 @x0)
      (FStar.UInt128.u64_mod_32
       (FStar.UInt64.mul (FStar.UInt128.u64_mod_32 @x0) (FStar.UInt128.u64_mod_32 @x1)))
      (FStar.UInt64.shift_right @x0 (FStar.UInt128.u32_32 Dummy_value))
      (FStar.UInt64.add
       (FStar.UInt64.mul
        (FStar.UInt64.shift_right @x0 (FStar.UInt128.u32_32 Dummy_value))
        (FStar.UInt128.u64_mod_32 @x1))
       (FStar.UInt64.shift_right
        (FStar.UInt64.mul (FStar.UInt128.u64_mod_32 @x0) (FStar.UInt128.u64_mod_32 @x1))
        (FStar.UInt128.u32_32 Dummy_value)))))
    :pattern ((FStar.UInt128.mul_wide_impl_t_ @x0 @x1))
    :qid equation_FStar.UInt128.mul_wide_impl_t_))
  :named equation_FStar.UInt128.mul_wide_impl_t_))
; Equation for FStar.UInt128.u32_32
;;; Fact-ids: Name FStar.UInt128.u32_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(930,4-930,10); use=FStar.UInt128.fst(930,4-930,10)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(930,4-930,10); use=FStar.UInt128.fst(930,4-930,10)
     (FStar.UInt128.u32_32 @u0)
     (FStar.UInt32.uint_to_t (BoxInt 32)))
    :pattern
     (;; def=FStar.UInt128.fst(930,4-930,10); use=FStar.UInt128.fst(930,4-930,10)
      (FStar.UInt128.u32_32 @u0))
    :qid equation_FStar.UInt128.u32_32))
  :named equation_FStar.UInt128.u32_32))
; Equation for FStar.UInt128.u32_combine'
;;; Fact-ids: Name FStar.UInt128.u32_combine'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1039,4-1039,16); use=FStar.UInt128.fst(1039,4-1039,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt128.u32_combine_ @x0 @x1)
     (FStar.UInt64.add @x1 (FStar.UInt64.shift_left @x0 (FStar.UInt128.u32_32 Dummy_value))))
    :pattern ((FStar.UInt128.u32_combine_ @x0 @x1))
    :qid equation_FStar.UInt128.u32_combine_))
  :named equation_FStar.UInt128.u32_combine_))
; Equation for FStar.UInt128.u64_l32_mask
;;; Fact-ids: Name FStar.UInt128.u64_l32_mask; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(915,4-915,16); use=FStar.UInt128.fst(915,4-915,16)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(915,4-915,16); use=FStar.UInt128.fst(915,4-915,16)
     (FStar.UInt128.u64_l32_mask @u0)
     (FStar.UInt64.uint_to_t (BoxInt 4294967295)))
    :pattern
     (;; def=FStar.UInt128.fst(915,4-915,16); use=FStar.UInt128.fst(915,4-915,16)
      (FStar.UInt128.u64_l32_mask @u0))
    :qid equation_FStar.UInt128.u64_l32_mask))
  :named equation_FStar.UInt128.u64_l32_mask))
; Equation for FStar.UInt128.u64_mod_32
;;; Fact-ids: Name FStar.UInt128.u64_mod_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(917,4-917,14); use=FStar.UInt128.fst(917,4-917,14)
  (forall ((@x0 Term))
   (! (=
     (FStar.UInt128.u64_mod_32 @x0)
     (FStar.UInt64.logand @x0 (FStar.UInt128.u64_l32_mask Dummy_value)))
    :pattern ((FStar.UInt128.u64_mod_32 @x0))
    :qid equation_FStar.UInt128.u64_mod_32))
  :named equation_FStar.UInt128.u64_mod_32))
; Equation for FStar.UInt128.v
;;; Fact-ids: Name FStar.UInt128.v; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(122,4-122,5); use=FStar.UInt128.fst(122,4-122,5)
  (forall ((@x0 Term))
   (! (=
     (FStar.UInt128.v @x0)
     (Prims.op_Addition
      (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x0))
      (Prims.op_Star
       (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x0))
       (Prims.pow2 (BoxInt 64)))))
    :pattern ((FStar.UInt128.v @x0))
    :qid equation_FStar.UInt128.v))
  :named equation_FStar.UInt128.v))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (= 166 (Term_constr_id (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3)))
    :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
    :qid fresh_token_FStar.Pervasives.Native.tuple4@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple4@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9))
     (and
      (is-FStar.Pervasives.Native.Mktuple4 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple4_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple4_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple4_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple4_@3 @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple4_@_a @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple4_@_b @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple4_@_c @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple4_@_d @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
; haseq for Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1))))
    :qid haseqTm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named haseqTm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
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
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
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
; haseq for Tm_refine_299cdcc01f6a92a9aba6ac38e6511305
;;; Fact-ids: Name FStar.UInt128.u32_combine'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1039,39-1039,44); use=FStar.UInt128.fst(1039,39-1039,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x0 @x1))))
    :qid haseqTm_refine_299cdcc01f6a92a9aba6ac38e6511305))
  :named haseqTm_refine_299cdcc01f6a92a9aba6ac38e6511305))
; haseq for Tm_refine_2d98f2f5de361516da3dbd9f556509e2
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,31-104,32); use=FStar.UInt64.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1))))
    :qid haseqTm_refine_2d98f2f5de361516da3dbd9f556509e2))
  :named haseqTm_refine_2d98f2f5de361516da3dbd9f556509e2))
; haseq for Tm_refine_30f3f52e40a256858476847156634935
;;; Fact-ids: Name FStar.UInt64.mul; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(143,27-143,28); use=FStar.UInt64.fsti(143,27-143,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_30f3f52e40a256858476847156634935 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_30f3f52e40a256858476847156634935 @x0 @x1))))
    :qid haseqTm_refine_30f3f52e40a256858476847156634935))
  :named haseqTm_refine_30f3f52e40a256858476847156634935))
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
; haseq for Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5
;;; Fact-ids: Name FStar.UInt128.u64_l32_mask; Namespace FStar.UInt128
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5))
   (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
  :named haseqTm_refine_48c02aeb52d751253bb6cbc645e3d0a5))
; haseq for Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,30-185,31); use=FStar.UInt64.fsti(185,30-185,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1))))
    :qid haseqTm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
  :named haseqTm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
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
; haseq for Tm_refine_795236a93a1d1200a603d7e92803ab81
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1046,8-1047,58); use=FStar.UInt128.fst(1046,8-1047,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x0 @x1))))
    :qid haseqTm_refine_795236a93a1d1200a603d7e92803ab81))
  :named haseqTm_refine_795236a93a1d1200a603d7e92803ab81))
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
; haseq for Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75
;;; Fact-ids: Name FStar.UInt128.u64_mod_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(917,33-917,38); use=FStar.UInt128.fst(917,33-917,38)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x0))))
    :qid haseqTm_refine_a8d13c9ec01c2b69d6d5e579825a4e75))
  :named haseqTm_refine_a8d13c9ec01c2b69d6d5e579825a4e75))
; haseq for Tm_refine_aaf4b91bb4948fc3363936261905af19
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl_t'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1016,41-1016,73); use=FStar.UInt128.fst(1016,41-1016,73)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max (U_max U_zero U_zero) U_zero) U_zero)
       (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max (U_max (U_max U_zero U_zero) U_zero) U_zero)
       (FStar.Pervasives.Native.tuple4
        U_zero
        U_zero
        U_zero
        U_zero
        (FStar.UInt64.t Dummy_value)
        (FStar.UInt64.t Dummy_value)
        (FStar.UInt64.t Dummy_value)
        (FStar.UInt64.t Dummy_value)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max (U_max U_zero U_zero) U_zero) U_zero)
        (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x0 @x1))))
    :qid haseqTm_refine_aaf4b91bb4948fc3363936261905af19))
  :named haseqTm_refine_aaf4b91bb4948fc3363936261905af19))
; haseq for Tm_refine_abdf9dfe68d7634503222a934e1ba5a5
;;; Fact-ids: Name FStar.UInt128.u32_32; Namespace FStar.UInt128
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_abdf9dfe68d7634503222a934e1ba5a5))
   (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
  :named haseqTm_refine_abdf9dfe68d7634503222a934e1ba5a5))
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
; haseq for Tm_refine_bc552b2c624e2add758b3ac761c0c563
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1))))
    :qid haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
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
; haseq for Tm_refine_ebf0af240d826e12ec6c1570ad81631c
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1))))
    :qid haseqTm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named haseqTm_refine_ebf0af240d826e12ec6c1570ad81631c))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.1))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.2))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.3))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (implies
      (and
       (HasType @x4 (Tm_type @u0))
       (HasType @x5 (Tm_type @u1))
       (HasType @x6 (Tm_type @u2))
       (HasType @x7 (Tm_type @u3)))
      (HasType
       (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u0 @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.4)))
  :named kinding_FStar.Pervasives.Native.tuple4@tok))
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
; Lemma: FStar.UInt128.u64_0_and
;;; Fact-ids: Name FStar.UInt128.u64_0_and; Namespace FStar.UInt128
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(842,9-842,20); use=FStar.UInt128.fst(842,9-842,20)
      (= (FStar.UInt64.v @x0) (BoxInt 0)))
     ;; def=FStar.UInt128.fst(842,25-842,51); use=FStar.UInt128.fst(842,25-842,51)
     (= (FStar.UInt64.v (FStar.UInt64.logand @x0 @x1)) (BoxInt 0)))
    :pattern ((FStar.UInt64.logand @x0 @x1))
    :qid lemma_FStar.UInt128.u64_0_and))
  :named lemma_FStar.UInt128.u64_0_and))
; Lemma: FStar.UInt128.u64_1s_and
;;; Fact-ids: Name FStar.UInt128.u64_1s_and; Namespace FStar.UInt128
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(847,9-847,30); use=FStar.UInt128.fst(850,4-850,14)
      (=
       (FStar.UInt64.v @x0)
       (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel (BoxInt 64)) (BoxInt 1)))
      ;; def=FStar.UInt128.fst(848,9-848,30); use=FStar.UInt128.fst(850,4-850,14)
      (=
       (FStar.UInt64.v @x1)
       (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel (BoxInt 64)) (BoxInt 1))))
     ;; def=FStar.UInt128.fst(848,35-848,71); use=FStar.UInt128.fst(850,4-850,14)
     (=
      (FStar.UInt64.v (FStar.UInt64.logand @x0 @x1))
      (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel (BoxInt 64)) (BoxInt 1))))
    :pattern ((FStar.UInt64.logand @x0 @x1))
    :qid lemma_FStar.UInt128.u64_1s_and))
  :named lemma_FStar.UInt128.u64_1s_and))
; Lemma: FStar.UInt128.u64_and_0
;;; Fact-ids: Name FStar.UInt128.u64_and_0; Namespace FStar.UInt128
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(837,9-837,20); use=FStar.UInt128.fst(839,4-839,13)
      (= (FStar.UInt64.v @x1) (BoxInt 0)))
     ;; def=FStar.UInt128.fst(837,25-837,51); use=FStar.UInt128.fst(839,4-839,13)
     (= (FStar.UInt64.v (FStar.UInt64.logand @x0 @x1)) (BoxInt 0)))
    :pattern ((FStar.UInt64.logand @x0 @x1))
    :qid lemma_FStar.UInt128.u64_and_0))
  :named lemma_FStar.UInt128.u64_and_0))
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
; Projector equation
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__high; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,36-114,40); use=FStar.UInt128.fst(114,36-114,40)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.__proj__Mkuint128__item__high @x0) (FStar.UInt128.Mkuint128_@high @x0))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__high @x0))
    :qid proj_equation_FStar.UInt128.Mkuint128_@high))
  :named proj_equation_FStar.UInt128.Mkuint128_@high))
; Projector equation
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__low; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,24-114,27); use=FStar.UInt128.fst(114,24-114,27)
  (forall ((@x0 Term))
   (! (= (FStar.UInt128.__proj__Mkuint128__item__low @x0) (FStar.UInt128.Mkuint128_@low @x0))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__low @x0))
    :qid proj_equation_FStar.UInt128.Mkuint128_@low))
  :named proj_equation_FStar.UInt128.Mkuint128_@low))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@0
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u3)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x9)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x10)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_4
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x11)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_a
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_b
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_c
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_d
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(209,21-209,68); use=FStar.UInt64.fsti(209,21-209,68)
      (=
       (FStar.UInt.shift_right (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named refinement_interpretation_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.UInt128.u32_combine'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1039,39-1039,44); use=FStar.UInt128.fst(1039,39-1039,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(1041,21-1041,70); use=FStar.UInt128.fst(1041,21-1041,70)
      (=
       (FStar.UInt64.v @x1)
       (Prims.op_Addition
        (Prims.op_Modulus
         (Prims.op_Star (FStar.UInt64.v @x2) (Prims.pow2 (BoxInt 32)))
         (Prims.pow2 (BoxInt 64)))
        (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_299cdcc01f6a92a9aba6ac38e6511305))
  :named refinement_interpretation_Tm_refine_299cdcc01f6a92a9aba6ac38e6511305))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,31-104,32); use=FStar.UInt64.fsti(104,31-104,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(106,21-106,57); use=FStar.UInt64.fsti(106,21-106,57)
      (=
       (FStar.UInt.add_mod (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
  :named refinement_interpretation_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.mul; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(143,27-143,28); use=FStar.UInt64.fsti(143,27-143,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_30f3f52e40a256858476847156634935 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(145,21-145,36); use=FStar.UInt64.fsti(145,21-145,36)
      (= (Prims.op_Star (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_30f3f52e40a256858476847156634935 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_30f3f52e40a256858476847156634935))
  :named refinement_interpretation_Tm_refine_30f3f52e40a256858476847156634935))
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
;;; Fact-ids: Name FStar.UInt128.u64_l32_mask; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(915,18-915,49); use=FStar.UInt128.fst(915,18-915,49)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(915,26-915,48); use=FStar.UInt128.fst(915,26-915,48)
      (= (FStar.UInt64.v @x1) (Prims.op_Subtraction (Prims.pow2 (BoxInt 32)) (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5))
    :qid refinement_interpretation_Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5))
  :named refinement_interpretation_Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,30-185,31); use=FStar.UInt64.fsti(185,30-185,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(187,21-187,43); use=FStar.UInt64.fsti(187,21-187,43)
      (=
       (FStar.UInt.logand (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
  :named refinement_interpretation_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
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
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1046,8-1047,58); use=FStar.UInt128.fst(1046,8-1047,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt128.t Dummy_value))
      ;; def=FStar.UInt128.fst(1046,13-1046,44); use=FStar.UInt128.fst(1046,13-1046,44)
      (=
       (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__low @x1))
       (FStar.UInt128.mul_wide_low @x2 @x3))
      ;; def=FStar.UInt128.fst(1047,13-1047,56); use=FStar.UInt128.fst(1047,13-1047,56)
      (=
       (FStar.UInt64.v (FStar.UInt128.__proj__Mkuint128__item__high @x1))
       (Prims.op_Modulus (FStar.UInt128.mul_wide_high @x2 @x3) (Prims.pow2 (BoxInt 64))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_795236a93a1d1200a603d7e92803ab81))
  :named refinement_interpretation_Tm_refine_795236a93a1d1200a603d7e92803ab81))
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
;;; Fact-ids: Name FStar.UInt128.u64_mod_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(917,33-917,38); use=FStar.UInt128.fst(917,33-917,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(919,21-919,48); use=FStar.UInt128.fst(919,21-919,48)
      (= (FStar.UInt64.v @x1) (Prims.op_Modulus (FStar.UInt64.v @x2) (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x2)))
    :qid refinement_interpretation_Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75))
  :named refinement_interpretation_Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl_t'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1016,41-1016,73); use=FStar.UInt128.fst(1016,41-1016,73)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple4
        U_zero
        U_zero
        U_zero
        U_zero
        (FStar.UInt64.t Dummy_value)
        (FStar.UInt64.t Dummy_value)
        (FStar.UInt64.t Dummy_value)
        (FStar.UInt64.t Dummy_value)))
      (let ((@lb4 @x1))
       ;; def=FStar.UInt128.fst(1019,4-1022,35); use=FStar.UInt128.fst(1019,4-1022,35)
       (and
        ;; def=FStar.UInt128.fst(1019,4-1019,33); use=FStar.UInt128.fst(1019,4-1019,33)
        (=
         (FStar.UInt64.v (FStar.Pervasives.Native.Mktuple4_@_1 @lb4))
         (Prims.op_Modulus (FStar.UInt64.v @x2) (Prims.pow2 (BoxInt 32))))
        ;; def=FStar.UInt128.fst(1020,4-1020,25); use=FStar.UInt128.fst(1020,4-1020,25)
        (=
         (FStar.UInt64.v (FStar.Pervasives.Native.Mktuple4_@_2 @lb4))
         (FStar.UInt128.pll_l @x2 @x3))
        ;; def=FStar.UInt128.fst(1021,4-1021,29); use=FStar.UInt128.fst(1021,4-1021,29)
        (=
         (FStar.UInt64.v (FStar.Pervasives.Native.Mktuple4_@_3 @lb4))
         (FStar.UInt128.h32 (FStar.UInt64.v @x2)))
        ;; def=FStar.UInt128.fst(1022,4-1022,35); use=FStar.UInt128.fst(1022,4-1022,35)
        (=
         (FStar.UInt64.v (FStar.Pervasives.Native.Mktuple4_@_4 @lb4))
         (Prims.op_Addition (FStar.UInt128.phl @x2 @x3) (FStar.UInt128.pll_h @x2 @x3)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_aaf4b91bb4948fc3363936261905af19))
  :named refinement_interpretation_Tm_refine_aaf4b91bb4948fc3363936261905af19))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.u32_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(930,13-930,35); use=FStar.UInt128.fst(930,13-930,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_abdf9dfe68d7634503222a934e1ba5a5)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt128.fst(930,21-930,34); use=FStar.UInt128.fst(930,21-930,34)
      (= (FStar.UInt32.v @x1) (BoxInt 32))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_abdf9dfe68d7634503222a934e1ba5a5))
    :qid refinement_interpretation_Tm_refine_abdf9dfe68d7634503222a934e1ba5a5))
  :named refinement_interpretation_Tm_refine_abdf9dfe68d7634503222a934e1ba5a5))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(214,21-214,67); use=FStar.UInt64.fsti(214,21-214,67)
      (=
       (FStar.UInt.shift_left (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named refinement_interpretation_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named refinement_kinding_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.UInt128.u32_combine'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1039,39-1039,44); use=FStar.UInt128.fst(1039,39-1039,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_299cdcc01f6a92a9aba6ac38e6511305))
  :named refinement_kinding_Tm_refine_299cdcc01f6a92a9aba6ac38e6511305))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,31-104,32); use=FStar.UInt64.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
  :named refinement_kinding_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.mul; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(143,27-143,28); use=FStar.UInt64.fsti(143,27-143,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_30f3f52e40a256858476847156634935 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_30f3f52e40a256858476847156634935 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_30f3f52e40a256858476847156634935))
  :named refinement_kinding_Tm_refine_30f3f52e40a256858476847156634935))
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
;;; Fact-ids: Name FStar.UInt128.u64_l32_mask; Namespace FStar.UInt128
(assert
 (! (HasType Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,30-185,31); use=FStar.UInt64.fsti(185,30-185,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
  :named refinement_kinding_Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb))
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
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1046,8-1047,58); use=FStar.UInt128.fst(1046,8-1047,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_795236a93a1d1200a603d7e92803ab81))
  :named refinement_kinding_Tm_refine_795236a93a1d1200a603d7e92803ab81))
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
;;; Fact-ids: Name FStar.UInt128.u64_mod_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(917,33-917,38); use=FStar.UInt128.fst(917,33-917,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75))
  :named refinement_kinding_Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl_t'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1016,41-1016,73); use=FStar.UInt128.fst(1016,41-1016,73)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x0 @x1)
     (Tm_type (U_max (U_max (U_max U_zero U_zero) U_zero) U_zero)))
    :pattern
     ((HasType
       (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x0 @x1)
       (Tm_type (U_max (U_max (U_max U_zero U_zero) U_zero) U_zero))))
    :qid refinement_kinding_Tm_refine_aaf4b91bb4948fc3363936261905af19))
  :named refinement_kinding_Tm_refine_aaf4b91bb4948fc3363936261905af19))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.u32_32; Namespace FStar.UInt128
(assert
 (! (HasType Tm_refine_abdf9dfe68d7634503222a934e1ba5a5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_abdf9dfe68d7634503222a934e1ba5a5))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named refinement_kinding_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple4))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple4))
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
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
      @x7)
     (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
       @x7))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Pervasives.Native.tuple4@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple4@tok))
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
; free var typing
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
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
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
; free var typing
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__high; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,36-114,40); use=FStar.UInt128.fst(114,36-114,40)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt128.uint128)
     (HasType (FStar.UInt128.__proj__Mkuint128__item__high @x0) (FStar.UInt64.t Dummy_value)))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__high @x0))
    :qid typing_FStar.UInt128.__proj__Mkuint128__item__high))
  :named typing_FStar.UInt128.__proj__Mkuint128__item__high))
; free var typing
;;; Fact-ids: Name FStar.UInt128.__proj__Mkuint128__item__low; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,24-114,27); use=FStar.UInt128.fst(114,24-114,27)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.UInt128.uint128)
     (HasType (FStar.UInt128.__proj__Mkuint128__item__low @x0) (FStar.UInt64.t Dummy_value)))
    :pattern ((FStar.UInt128.__proj__Mkuint128__item__low @x0))
    :qid typing_FStar.UInt128.__proj__Mkuint128__item__low))
  :named typing_FStar.UInt128.__proj__Mkuint128__item__low))
; free var typing
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1045,4-1045,17); use=FStar.UInt128.fst(1045,4-1045,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType
      (FStar.UInt128.mul_wide_impl @x0 @x1)
      (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x0 @x1)))
    :pattern ((FStar.UInt128.mul_wide_impl @x0 @x1))
    :qid typing_FStar.UInt128.mul_wide_impl))
  :named typing_FStar.UInt128.mul_wide_impl))
; free var typing
;;; Fact-ids: Name FStar.UInt128.mul_wide_impl_t'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1016,4-1016,20); use=FStar.UInt128.fst(1016,4-1016,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType
      (FStar.UInt128.mul_wide_impl_t_ @x0 @x1)
      (Tm_refine_aaf4b91bb4948fc3363936261905af19 @x0 @x1)))
    :pattern ((FStar.UInt128.mul_wide_impl_t_ @x0 @x1))
    :qid typing_FStar.UInt128.mul_wide_impl_t_))
  :named typing_FStar.UInt128.mul_wide_impl_t_))
; free var typing
;;; Fact-ids: Name FStar.UInt128.u32_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(930,4-930,10); use=FStar.UInt128.fst(930,4-930,10)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.u32_32 @u0) Tm_refine_abdf9dfe68d7634503222a934e1ba5a5)
    :pattern ((FStar.UInt128.u32_32 @u0))
    :qid typing_FStar.UInt128.u32_32))
  :named typing_FStar.UInt128.u32_32))
; free var typing
;;; Fact-ids: Name FStar.UInt128.u32_combine'; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(1039,4-1039,16); use=FStar.UInt128.fst(1039,4-1039,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt128.fst(1040,12-1040,32); use=FStar.UInt128.fst(1040,12-1040,32)
      (< (BoxInt_proj_0 (FStar.UInt64.v @x1)) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType
      (FStar.UInt128.u32_combine_ @x0 @x1)
      (Tm_refine_299cdcc01f6a92a9aba6ac38e6511305 @x0 @x1)))
    :pattern ((FStar.UInt128.u32_combine_ @x0 @x1))
    :qid typing_FStar.UInt128.u32_combine_))
  :named typing_FStar.UInt128.u32_combine_))
; free var typing
;;; Fact-ids: Name FStar.UInt128.u64_l32_mask; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(915,4-915,16); use=FStar.UInt128.fst(915,4-915,16)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.u64_l32_mask @u0) Tm_refine_48c02aeb52d751253bb6cbc645e3d0a5)
    :pattern ((FStar.UInt128.u64_l32_mask @u0))
    :qid typing_FStar.UInt128.u64_l32_mask))
  :named typing_FStar.UInt128.u64_l32_mask))
; free var typing
;;; Fact-ids: Name FStar.UInt128.u64_mod_32; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(917,4-917,14); use=FStar.UInt128.fst(917,4-917,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt128.u64_mod_32 @x0) (Tm_refine_a8d13c9ec01c2b69d6d5e579825a4e75 @x0)))
    :pattern ((FStar.UInt128.u64_mod_32 @x0))
    :qid typing_FStar.UInt128.u64_mod_32))
  :named typing_FStar.UInt128.u64_mod_32))
; free var typing
;;; Fact-ids: Name FStar.UInt128.v; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(122,4-122,5); use=FStar.UInt128.fst(122,4-122,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt128.t Dummy_value))
     (HasType (FStar.UInt128.v @x0) (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))
    :pattern ((FStar.UInt128.v @x0))
    :qid typing_FStar.UInt128.v))
  :named typing_FStar.UInt128.v))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
; free var typing
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,4-87,7); use=FStar.UInt64.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add @x0 @x1) (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
    :pattern ((FStar.UInt64.add @x0 @x1))
    :qid typing_FStar.UInt64.add))
  :named typing_FStar.UInt64.add))
; free var typing
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,4-104,11); use=FStar.UInt64.fsti(104,4-104,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add_mod @x0 @x1) (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1)))
    :pattern ((FStar.UInt64.add_mod @x0 @x1))
    :qid typing_FStar.UInt64.add_mod))
  :named typing_FStar.UInt64.add_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt64.logand; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(185,4-185,10); use=FStar.UInt64.fsti(185,4-185,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.logand @x0 @x1) (Tm_refine_4a73301fbc41c8e432f23b6aef69a5eb @x0 @x1)))
    :pattern ((FStar.UInt64.logand @x0 @x1))
    :qid typing_FStar.UInt64.logand))
  :named typing_FStar.UInt64.logand))
; free var typing
;;; Fact-ids: Name FStar.UInt64.mul; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(143,4-143,7); use=FStar.UInt64.fsti(143,4-143,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(144,12-144,32); use=FStar.UInt64.fsti(144,12-144,32)
      (Valid
       ;; def=FStar.UInt64.fsti(144,12-144,32); use=FStar.UInt64.fsti(144,12-144,32)
       (FStar.UInt.size (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.mul @x0 @x1) (Tm_refine_30f3f52e40a256858476847156634935 @x0 @x1)))
    :pattern ((FStar.UInt64.mul @x0 @x1))
    :qid typing_FStar.UInt64.mul))
  :named typing_FStar.UInt64.mul))
; free var typing
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,4-212,14); use=FStar.UInt64.fsti(212,4-212,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt64.fsti(213,12-213,28)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt64.shift_left @x0 @x1) (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1)))
    :pattern ((FStar.UInt64.shift_left @x0 @x1))
    :qid typing_FStar.UInt64.shift_left))
  :named typing_FStar.UInt64.shift_left))
; free var typing
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,4-207,15); use=FStar.UInt64.fsti(207,4-207,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt64.fsti(208,12-208,28)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType
      (FStar.UInt64.shift_right @x0 @x1)
      (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1)))
    :pattern ((FStar.UInt64.shift_right @x0 @x1))
    :qid typing_FStar.UInt64.shift_right))
  :named typing_FStar.UInt64.shift_right))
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

; Encoding query formula : forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt64.v x * FStar.UInt64.v y ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.UInt128.mul_wide_low x y == FStar.UInt64.v x * FStar.UInt64.v y % Prims.pow2 64 ==>
;           (forall (pure_result: Prims.unit).
;               FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 64 == FStar.UInt128.mul_wide_high x y ==>
;               (forall (pure_result: Prims.unit).
;                   FStar.UInt64.v x * FStar.UInt64.v y / Prims.pow2 64 < Prims.pow2 64 ==>
;                   FStar.UInt128.mul_wide_high x y >= 0 /\
;                   (forall (return_val: Prims.nat).
;                       return_val == FStar.UInt128.mul_wide_high x y ==>
;                       FStar.UInt128.mul_wide_high x y < Prims.pow2 64 /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.UInt128.mul_wide_high x y % Prims.pow2 64 =
;                           FStar.UInt128.mul_wide_high x y ==>
;                           (forall (return_val:
;                               r:
;                               FStar.UInt128.t
;                                 { FStar.UInt64.v r.low == FStar.UInt128.mul_wide_low x y /\
;                                   FStar.UInt64.v r.high ==
;                                   FStar.UInt128.mul_wide_high x y % Prims.pow2 64 }).
;                               return_val == FStar.UInt128.mul_wide_impl x y ==>
;                               return_val == FStar.UInt128.mul_wide_impl x y ==>
;                               (forall (return_val: FStar.UInt128.t).
;                                   return_val == return_val ==> p return_val)))))))) /\
;   (forall (p: Prims.pure_post FStar.UInt128.t).
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt64.v x * FStar.UInt64.v y ==> p pure_result) ==>
;       (forall (pure_result: FStar.UInt128.t).
;           FStar.UInt128.v pure_result == FStar.UInt64.v x * FStar.UInt64.v y ==>
;           pure_result == FStar.UInt128.mul_wide_impl x y ==>
;           (forall (return_val: FStar.UInt128.t). return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_wide’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1230,2-1234,19)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_1 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fst(1229,21-1229,45); use=FStar.UInt128.fst(1230,2-1234,19)
               (or
                label_2
                ;; def=FStar.UInt128.fst(1229,21-1229,45); use=FStar.UInt128.fst(1230,2-1234,19)
                (= (FStar.UInt128.v @x3) (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
                (ApplyTT @x2 @x3)))
             :qid @query.2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1230,2-1230,17)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.UInt128.fst(1114,8-1114,59); use=FStar.UInt128.fst(1230,2-1230,17)
              (=
               (FStar.UInt128.mul_wide_low @x0 @x1)
               (Prims.op_Modulus
                (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                (Prims.pow2 (BoxInt 64)))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1231,2-1231,18)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.UInt128.fst(1216,8-1216,60); use=FStar.UInt128.fst(1231,2-1231,18)
                 (=
                  (Prims.op_Division
                   (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                   (Prims.pow2 (BoxInt 64)))
                  (FStar.UInt128.mul_wide_high @x0 @x1)))
                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1232,2-1232,19)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.unit)
                    ;; def=FStar.UInt128.fst(1222,8-1222,33); use=FStar.UInt128.fst(1232,2-1232,19)
                    (<
                     (BoxInt_proj_0
                      (Prims.op_Division
                       (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1))
                       (Prims.pow2 (BoxInt 64))))
                     (BoxInt_proj_0 (Prims.pow2 (BoxInt 64)))))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(1230,2-1234,19)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1233,20-1233,39)
                    (or
                     label_3
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(1233,20-1233,39)
                     (>=
                      (BoxInt_proj_0 (FStar.UInt128.mul_wide_high @x0 @x1))
                      (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1230,2-1234,19)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.nat)
                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1230,2-1234,19)
                        (= @x6 (FStar.UInt128.mul_wide_high @x0 @x1)))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(1233,7-1233,19)
                       (and
                        ;; def=FStar.Math.Lemmas.fsti(166,52-166,59); use=FStar.UInt128.fst(1233,7-1233,19)
                        (or
                         label_4
                         ;; def=FStar.Math.Lemmas.fsti(166,52-166,59); use=FStar.UInt128.fst(1233,7-1233,19)
                         (<
                          (BoxInt_proj_0 (FStar.UInt128.mul_wide_high @x0 @x1))
                          (BoxInt_proj_0 (Prims.pow2 (BoxInt 64)))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1233,7-1233,19)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.unit)
                            ;; def=FStar.Math.Lemmas.fsti(166,70-166,81); use=FStar.UInt128.fst(1233,7-1233,19)
                            (=
                             (Prims.op_Modulus
                              (FStar.UInt128.mul_wide_high @x0 @x1)
                              (Prims.pow2 (BoxInt 64)))
                             (FStar.UInt128.mul_wide_high @x0 @x1)))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(1230,2-1234,19)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 (Tm_refine_795236a93a1d1200a603d7e92803ab81 @x0 @x1))
                               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(1230,2-1234,19)
                               (= @x8 (FStar.UInt128.mul_wide_impl @x0 @x1))
                               ;; def=FStar.UInt128.fst(1227,32-1234,19); use=FStar.UInt128.fst(1230,2-1234,19)
                               (= @x8 (FStar.UInt128.mul_wide_impl @x0 @x1)))
                              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 (FStar.UInt128.t Dummy_value))
                                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                  (= @x9 @x8))
                                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                 (Valid
                                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                  (ApplyTT @x2 @x9)))
                                :qid @query.9)))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero (FStar.UInt128.t Dummy_value)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1230,2-1234,19)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_5 (HasType @x3 (FStar.UInt128.t Dummy_value)))
               ;; def=FStar.UInt128.fsti(167,21-167,45); use=FStar.UInt128.fst(1230,2-1234,19)
               (or
                label_6
                ;; def=FStar.UInt128.fsti(167,21-167,45); use=FStar.UInt128.fst(1230,2-1234,19)
                (= (FStar.UInt128.v @x3) (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(1230,2-1234,19)
                (ApplyTT @x2 @x3)))
             :qid @query.11)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(1230,2-1234,19)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt128.t Dummy_value))
              ;; def=FStar.UInt128.fst(1229,21-1229,45); use=FStar.UInt128.fst(1230,2-1234,19)
              (= (FStar.UInt128.v @x3) (Prims.op_Star (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
              ;; def=FStar.UInt128.fst(1230,2-1234,19); use=FStar.UInt128.fst(1230,2-1234,19)
              (= @x3 (FStar.UInt128.mul_wide_impl @x0 @x1)))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt128.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x4 @x3))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x2 @x4)))
               :qid @query.13)))
            :qid @query.12)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt128.mul_wide, 1)
; STATUS: unsat
