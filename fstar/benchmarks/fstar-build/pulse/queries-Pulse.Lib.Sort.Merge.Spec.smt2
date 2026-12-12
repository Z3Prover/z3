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
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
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
(declare-fun Prims.guard_free (Term) Term)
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
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a -> _: a -> Prims.int
(declare-fun Tm_arrow_8f815847576b06a4541db89ea75d8ba6 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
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
; kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(519,23-519,51); use=FStar.List.Tot.Base.fst(519,34-520,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
  :named kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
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
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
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
; universe local constant
(declare-fun uu___1253 () Universe)
; t : Type (Type)
(declare-fun x_1c33c3a70220483505ea9b7b4321397a_1 () Term)
; binder_x_1c33c3a70220483505ea9b7b4321397a_1
;;; Fact-ids: 
(assert
 (! (HasType x_1c33c3a70220483505ea9b7b4321397a_1 (Tm_type uu___1253))
  :named binder_x_1c33c3a70220483505ea9b7b4321397a_1))
; compare : _: t -> _: t -> Prims.int (_: t -> _: t -> Prims.int)
(declare-fun x_147104fae041f4ab54329e81d677cf01_2 () Term)
; _: t -> _: t -> int
(declare-fun Tm_arrow_06b60f4f6bf722b49ad252f755269a92 (Universe) Term)
; kinding_Tm_arrow_06b60f4f6bf722b49ad252f755269a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-8,25); use=Pulse.Lib.Sort.Merge.Spec.fst(8,12-8,25)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_06b60f4f6bf722b49ad252f755269a92))
  :named kinding_Tm_arrow_06b60f4f6bf722b49ad252f755269a92))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-8,25); use=Pulse.Lib.Sort.Merge.Spec.fst(8,12-8,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_06b60f4f6bf722b49ad252f755269a92))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_06b60f4f6bf722b49ad252f755269a92))
; interpretation_Tm_arrow_06b60f4f6bf722b49ad252f755269a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-8,25); use=Pulse.Lib.Sort.Merge.Spec.fst(8,12-8,25)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-8,25); use=Pulse.Lib.Sort.Merge.Spec.fst(8,12-8,25)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_1c33c3a70220483505ea9b7b4321397a_1)
          (HasType @x3 x_1c33c3a70220483505ea9b7b4321397a_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_06b60f4f6bf722b49ad252f755269a92.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-8,25); use=Pulse.Lib.Sort.Merge.Spec.fst(8,12-8,25)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_1c33c3a70220483505ea9b7b4321397a_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_06b60f4f6bf722b49ad252f755269a92.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_06b60f4f6bf722b49ad252f755269a92))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_06b60f4f6bf722b49ad252f755269a92))
; binder_x_147104fae041f4ab54329e81d677cf01_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_147104fae041f4ab54329e81d677cf01_2
   (Tm_arrow_06b60f4f6bf722b49ad252f755269a92 uu___1253))
  :named binder_x_147104fae041f4ab54329e81d677cf01_2))
; accu : Prims.list t (Prims.list t)
(declare-fun x_3fca64179695c5f6ecf53460cf8fc222_3 () Term)
; binder_x_3fca64179695c5f6ecf53460cf8fc222_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3fca64179695c5f6ecf53460cf8fc222_3
   (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))
  :named binder_x_3fca64179695c5f6ecf53460cf8fc222_3))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_3fca64179695c5f6ecf53460cf8fc222_4 () Term)
; binder_x_3fca64179695c5f6ecf53460cf8fc222_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_3fca64179695c5f6ecf53460cf8fc222_4
   (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))
  :named binder_x_3fca64179695c5f6ecf53460cf8fc222_4))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_3fca64179695c5f6ecf53460cf8fc222_5 () Term)
; binder_x_3fca64179695c5f6ecf53460cf8fc222_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_3fca64179695c5f6ecf53460cf8fc222_5
   (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))
  :named binder_x_3fca64179695c5f6ecf53460cf8fc222_5))

(declare-fun Tm_refine_e7130fc1d7f12202c7926e3372f1938f (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(11,3-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(11,3-25,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e7130fc1d7f12202c7926e3372f1938f))
  :named refinement_kinding_Tm_refine_e7130fc1d7f12202c7926e3372f1938f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(11,3-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(11,3-25,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
      (Valid
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Addition
         (FStar.List.Tot.Base.length @u2 @x3 @x4)
         (FStar.List.Tot.Base.length @u2 @x3 @x1))
        (Prims.op_Addition
         (FStar.List.Tot.Base.length
          @u2
          x_1c33c3a70220483505ea9b7b4321397a_1
          x_3fca64179695c5f6ecf53460cf8fc222_4)
         (FStar.List.Tot.Base.length
          @u2
          x_1c33c3a70220483505ea9b7b4321397a_1
          x_3fca64179695c5f6ecf53460cf8fc222_5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_e7130fc1d7f12202c7926e3372f1938f))
  :named refinement_interpretation_Tm_refine_e7130fc1d7f12202c7926e3372f1938f))
; haseq for Tm_refine_e7130fc1d7f12202c7926e3372f1938f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(11,3-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(11,3-25,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u0 @x1 @x2))))
    :qid haseqTm_refine_e7130fc1d7f12202c7926e3372f1938f))
  :named haseqTm_refine_e7130fc1d7f12202c7926e3372f1938f))
(declare-fun Pulse.Lib.Sort.Merge.Spec.spec_merge (Universe Term Term Term Term Term) Term)


; compare: (_: t -> _: t -> int) ->     accu: list t ->     l1: list t ->     l2:       list t         { List.Tot.Base.length l1 + List.Tot.Base.length l2 <<           List.Tot.Base.length l1 + List.Tot.Base.length l2 }   -> Tot (bool & list t)
(declare-fun Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 (Universe) Term)
; kinding_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44))
  :named kinding_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44))
; interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType @x5 (Prims.list @u1 @x2))
          (HasType @x6 (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u1 @x2 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (FStar.Pervasives.Native.tuple2 U_zero @u1 Prims.bool (Prims.list @u1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44.2))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44.3))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44.4))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(7,4-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(7,7-25,46)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType @x5 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44))
(declare-fun Pulse.Lib.Sort.Merge.Spec.spec_merge@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Sort.Merge.Spec.spec_merge@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       (Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Sort.Merge.Spec.spec_merge@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5))
      :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge.1))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge@tok @u0))
    :qid token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge))
  :named token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Sort.Merge.Spec.spec_merge@tok @u0)
     (Tm_arrow_7fa9589a670dbce60c1d8f0f706daa44 @u0))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge@tok @u0))
    :qid function_token_typing_Pulse.Lib.Sort.Merge.Spec.spec_merge))
  :named function_token_typing_Pulse.Lib.Sort.Merge.Spec.spec_merge))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType @x4 (Prims.list @u0 @x1))
      (HasType @x5 (Tm_refine_e7130fc1d7f12202c7926e3372f1938f @u0 @x1 @x4)))
     (HasType
      (Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.tuple2 U_zero @u0 Prims.bool (Prims.list @u0 @x1))))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.Sort.Merge.Spec.spec_merge))
  :named typing_Pulse.Lib.Sort.Merge.Spec.spec_merge))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.bool & Prims.list t)).
;   (forall (x: Prims.bool & Prims.list t). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) /\ ~(Nil? (l1, l2)._1) /\ ~(Nil? (l1, l2)._2) ==>
;     Prims.l_False) /\
;   (forall (b: t) (b: Prims.list t) (b: t) (b: Prims.list t).
;       (l1, l2) == (b :: b, b :: b) ==>
;       (forall (b: Prims.int).
;           compare b b == b ==>
;           (forall (k: Prims.pure_post (Prims.bool & Prims.list t)).
;               (forall (x: Prims.bool & Prims.list t). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(b = 0 = true) ==>
;               (forall (b: Prims.bool).
;                   b = 0 == b ==>
;                   (forall (k: Prims.pure_post (Prims.bool & Prims.list t)).
;                       (forall (x: Prims.bool & Prims.list t). {:pattern Prims.guard_free (k x)} k x) ==>
;                       (b < 0 == true ==>
;                         FStar.List.Tot.Base.length b + FStar.List.Tot.Base.length l2 <<
;                         FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2) /\
;                       (~(b < 0 = true) ==>
;                         (forall (b: Prims.bool).
;                             b < 0 == b ==>
;                             FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length b <<
;                             FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec spec_merge’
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
         uu___1253
         (FStar.Pervasives.Native.tuple2
          U_zero
          uu___1253
          Prims.bool
          (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
      (and
       (implies
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(15,5-25,9); use=Pulse.Lib.Sort.Merge.Spec.fst(15,5-25,9)
        (and
         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(15,5-15,25); use=Pulse.Lib.Sort.Merge.Spec.fst(15,5-15,25)
         (not
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(15,5-15,25); use=Pulse.Lib.Sort.Merge.Spec.fst(15,5-15,25)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___1253
             x_1c33c3a70220483505ea9b7b4321397a_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___1253
              uu___1253
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___1253
               uu___1253
               (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
               (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
               x_3fca64179695c5f6ecf53460cf8fc222_4
               x_3fca64179695c5f6ecf53460cf8fc222_5))))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___1253
             x_1c33c3a70220483505ea9b7b4321397a_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___1253
              uu___1253
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___1253
               uu___1253
               (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
               (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
               x_3fca64179695c5f6ecf53460cf8fc222_4
               x_3fca64179695c5f6ecf53460cf8fc222_5))))))
         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(24,4-24,9); use=Pulse.Lib.Sort.Merge.Spec.fst(24,4-24,9)
         (not
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(24,4-24,9); use=Pulse.Lib.Sort.Merge.Spec.fst(24,4-24,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___1253
            x_1c33c3a70220483505ea9b7b4321397a_1
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             uu___1253
             uu___1253
             (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
             (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
             (FStar.Pervasives.Native.Mktuple2
              uu___1253
              uu___1253
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              x_3fca64179695c5f6ecf53460cf8fc222_4
              x_3fca64179695c5f6ecf53460cf8fc222_5)))))
         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(25,4-25,9); use=Pulse.Lib.Sort.Merge.Spec.fst(25,4-25,9)
         (not
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(25,4-25,9); use=Pulse.Lib.Sort.Merge.Spec.fst(25,4-25,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___1253
            x_1c33c3a70220483505ea9b7b4321397a_1
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             uu___1253
             uu___1253
             (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
             (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
             (FStar.Pervasives.Native.Mktuple2
              uu___1253
              uu___1253
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
              x_3fca64179695c5f6ecf53460cf8fc222_4
              x_3fca64179695c5f6ecf53460cf8fc222_5))))))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 x_1c33c3a70220483505ea9b7b4321397a_1)
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_1c33c3a70220483505ea9b7b4321397a_1)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,8-15,25); use=Pulse.Lib.Sort.Merge.Spec.fst(14,8-15,25)
                    (=
                     (FStar.Pervasives.Native.Mktuple2
                      uu___1253
                      uu___1253
                      (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
                      (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
                      x_3fca64179695c5f6ecf53460cf8fc222_4
                      x_3fca64179695c5f6ecf53460cf8fc222_5)
                     (FStar.Pervasives.Native.Mktuple2
                      uu___1253
                      uu___1253
                      (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
                      (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1)
                      (Prims.Cons uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1 @x1 @x2)
                      (Prims.Cons uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1 @x3 @x4))))
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.int)
                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(16,14-16,31); use=Pulse.Lib.Sort.Merge.Spec.fst(16,14-16,31)
                       (= (ApplyTT (ApplyTT x_147104fae041f4ab54329e81d677cf01_2 @x1) @x3) @x5))
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType
                           @x6
                           (Prims.pure_post
                            uu___1253
                            (FStar.Pervasives.Native.tuple2
                             U_zero
                             uu___1253
                             Prims.bool
                             (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))))
                          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                          (forall ((@x7 Term))
                           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                            (Valid
                             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                             (ApplyTT @x6 @x7))
                            :pattern ((ApplyTT @x6 @x7))
                            :qid @query.8))
                          ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                          (not
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(17,9-17,14); use=Pulse.Lib.Sort.Merge.Spec.fst(17,9-17,14)
                           (= (Prims.op_Equality Prims.int @x5 (BoxInt 0)) (BoxBool true))))
                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Prims.bool)
                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(17,9-22,63); use=Pulse.Lib.Sort.Merge.Spec.fst(17,9-22,63)
                             (= (Prims.op_Equality Prims.int @x5 (BoxInt 0)) @x7))
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x8
                                 (Prims.pure_post
                                  uu___1253
                                  (FStar.Pervasives.Native.tuple2
                                   U_zero
                                   uu___1253
                                   Prims.bool
                                   (Prims.list uu___1253 x_1c33c3a70220483505ea9b7b4321397a_1))))
                                ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                                (forall ((@x9 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                                   (ApplyTT @x8 @x9))
                                  :pattern ((ApplyTT @x8 @x9))
                                  :qid @query.11)))
                               ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                               (and
                                (implies
                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(19,14-19,19); use=Pulse.Lib.Sort.Merge.Spec.fst(19,14-19,19)
                                 (= (Prims.op_LessThan @x5 (BoxInt 0)) (BoxBool true))
                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(20,64-20,66)
                                 (or
                                  label_2
                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(20,64-20,66)
                                  (Valid
                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(20,64-20,66)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    Prims.int
                                    Prims.int
                                    (Prims.op_Addition
                                     (FStar.List.Tot.Base.length
                                      uu___1253
                                      x_1c33c3a70220483505ea9b7b4321397a_1
                                      @x2)
                                     (FStar.List.Tot.Base.length
                                      uu___1253
                                      x_1c33c3a70220483505ea9b7b4321397a_1
                                      x_3fca64179695c5f6ecf53460cf8fc222_5))
                                    (Prims.op_Addition
                                     (FStar.List.Tot.Base.length
                                      uu___1253
                                      x_1c33c3a70220483505ea9b7b4321397a_1
                                      x_3fca64179695c5f6ecf53460cf8fc222_4)
                                     (FStar.List.Tot.Base.length
                                      uu___1253
                                      x_1c33c3a70220483505ea9b7b4321397a_1
                                      x_3fca64179695c5f6ecf53460cf8fc222_5))))))
                                (implies
                                 ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                                 (not
                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(19,14-19,19); use=Pulse.Lib.Sort.Merge.Spec.fst(19,14-19,19)
                                  (= (Prims.op_LessThan @x5 (BoxInt 0)) (BoxBool true)))
                                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType @x9 Prims.bool)
                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(19,14-22,63); use=Pulse.Lib.Sort.Merge.Spec.fst(19,14-22,63)
                                     (= (Prims.op_LessThan @x5 (BoxInt 0)) @x9))
                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(22,60-22,63)
                                    (or
                                     label_3
                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(22,60-22,63)
                                     (Valid
                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(14,2-25,46); use=Pulse.Lib.Sort.Merge.Spec.fst(22,60-22,63)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       Prims.int
                                       Prims.int
                                       (Prims.op_Addition
                                        (FStar.List.Tot.Base.length
                                         uu___1253
                                         x_1c33c3a70220483505ea9b7b4321397a_1
                                         x_3fca64179695c5f6ecf53460cf8fc222_4)
                                        (FStar.List.Tot.Base.length
                                         uu___1253
                                         x_1c33c3a70220483505ea9b7b4321397a_1
                                         @x4))
                                       (Prims.op_Addition
                                        (FStar.List.Tot.Base.length
                                         uu___1253
                                         x_1c33c3a70220483505ea9b7b4321397a_1
                                         x_3fca64179695c5f6ecf53460cf8fc222_4)
                                        (FStar.List.Tot.Base.length
                                         uu___1253
                                         x_1c33c3a70220483505ea9b7b4321397a_1
                                         x_3fca64179695c5f6ecf53460cf8fc222_5))))))
                                   :qid @query.12)))))
                              :qid @query.10)))
                           :qid @query.9)))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.spec_merge, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Properties.sorted (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Properties.sorted.fuel_instrumented (Fuel Universe Term Term) Term)
; Token for fuel-instrumented partial applications
(declare-fun FStar.List.Tot.Properties.sorted.fuel_instrumented_token (Universe) Term)
(declare-fun FStar.List.Tot.Properties.sorted@tok (Universe) Term)
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Tm_abs_ee438e9f848bef4482415294455a8894 (Universe Term Term Fuel) Term)
; f: (_: a -> _: a -> Prims.bool) -> _: Prims.list a -> Prims.bool
(declare-fun Tm_arrow_065cb69b9479c861851618481e706d0f (Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; _: Prims.list a -> Prims.bool
(declare-fun Tm_arrow_99d3dc5e400f77bf5de78928eec28843 (Universe Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Properties.sorted @u0 @x1 @x2)
     (FStar.List.Tot.Properties.sorted.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Properties.sorted.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Properties.sorted.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Properties.sorted.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.List.Tot.Properties.append_sorted; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Properties.sorted @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.List.Tot.Properties.sorted@tok @u0) @x1) @x2))
    :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
    :qid @kick_partial_app_2d25da66de5b990c560bf949c989d76a))
  :named @kick_partial_app_2d25da66de5b990c560bf949c989d76a))
; interpretation_Tm_arrow_065cb69b9479c861851618481e706d0f
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,66); use=FStar.List.Tot.Properties.fsti(426,19-426,66)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_065cb69b9479c861851618481e706d0f @u1))
     (and
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,66); use=FStar.List.Tot.Properties.fsti(426,19-426,66)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_065cb69b9479c861851618481e706d0f.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,66); use=FStar.List.Tot.Properties.fsti(426,19-426,66)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_065cb69b9479c861851618481e706d0f.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_065cb69b9479c861851618481e706d0f @u1)))
    :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_065cb69b9479c861851618481e706d0f))
  :named FStar.List.Tot.Properties_interpretation_Tm_arrow_065cb69b9479c861851618481e706d0f))
; interpretation_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2)))
    :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
; interpretation_Tm_arrow_99d3dc5e400f77bf5de78928eec28843
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,52-426,66); use=FStar.List.Tot.Properties.fsti(426,52-426,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u1 @x2))
     (and
      ;; def=FStar.List.Tot.Properties.fsti(426,52-426,66); use=FStar.List.Tot.Properties.fsti(426,52-426,66)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_99d3dc5e400f77bf5de78928eec28843.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u1 @x2)))
    :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_99d3dc5e400f77bf5de78928eec28843))
  :named FStar.List.Tot.Properties_interpretation_Tm_arrow_99d3dc5e400f77bf5de78928eec28843))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Properties.sorted
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
     (=
      (FStar.List.Tot.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (Tm_abs_ee438e9f848bef4482415294455a8894 @u1 @x2 @x3 @u0)))
    :weight 0
    :pattern ((FStar.List.Tot.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Properties.sorted.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Properties.sorted.fuel_instrumented))
; Fuel token correspondence
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! (and
   ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
   (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (=
      (ApplyTT
       (ApplyTT (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u1) @u0) @x2)
       @x3)
      (FStar.List.Tot.Properties.sorted.fuel_instrumented @u0 @u1 @x2 @x3))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u1) @u0) @x2)
        @x3))
     :qid fuel_token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented_token))
   ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
   (forall ((@u0 Universe))
    (! (and
      (IsTotFun (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u0))
      ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
      (forall ((@u1 Fuel))
       (! (IsTotFun (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u0) @u1))
        :pattern ((ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u0) @u1))
        :qid fuel_token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented_token.2))
      ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
      (forall ((@u1 Fuel) (@x2 Term))
       (! (IsTotFun
         (ApplyTT (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u0) @u1) @x2))
        :pattern
         ((ApplyTT (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u0) @u1) @x2))
        :qid fuel_token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented_token.3)))
     :qid fuel_token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented_token.1)))
  :named fuel_token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented_token))
; function token typing
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.List.Tot.Properties.sorted@tok @u0)
     (Tm_arrow_065cb69b9479c861851618481e706d0f @u0))
    :pattern ((FStar.List.Tot.Properties.sorted@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Properties.sorted))
  :named function_token_typing_FStar.List.Tot.Properties.sorted))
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
; interpretation_Tm_abs_ee438e9f848bef4482415294455a8894
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,69-429,41); use=FStar.List.Tot.Properties.fsti(426,69-429,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Fuel))
   (! (=
     (ApplyTT (Tm_abs_ee438e9f848bef4482415294455a8894 @u1 @x2 @x3 @u4) @x0)
     (let ((@lb5 @x0))
      (ite
       (is-Prims.Nil @lb5)
       (BoxBool true)
       (ite
        (and (is-Prims.Cons @lb5) (is-Prims.Nil (Prims.Cons_@tl @lb5)))
        (BoxBool true)
        (ite
         (and (is-Prims.Cons @lb5) (is-Prims.Cons (Prims.Cons_@tl @lb5)))
         (Prims.op_AmpAmp
          (ApplyTT (ApplyTT @x3 (Prims.Cons_@hd @lb5)) (Prims.Cons_@hd (Prims.Cons_@tl @lb5)))
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token @u1) @u4)
             @x2)
            @x3)
           (Prims.Cons
            @u1
            @x2
            (Prims.Cons_@hd (Prims.Cons_@tl @lb5))
            (Prims.Cons_@tl (Prims.Cons_@tl @lb5)))))
         Tm_unit)))))
    :pattern ((ApplyTT (Tm_abs_ee438e9f848bef4482415294455a8894 @u1 @x2 @x3 @u4) @x0))
    :qid interpretation_Tm_abs_ee438e9f848bef4482415294455a8894))
  :named interpretation_Tm_abs_ee438e9f848bef4482415294455a8894))
; kinding_Tm_arrow_065cb69b9479c861851618481e706d0f
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,66); use=FStar.List.Tot.Properties.fsti(426,19-426,66)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_065cb69b9479c861851618481e706d0f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_065cb69b9479c861851618481e706d0f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_065cb69b9479c861851618481e706d0f))
  :named kinding_Tm_arrow_065cb69b9479c861851618481e706d0f))
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
; kinding_Tm_arrow_99d3dc5e400f77bf5de78928eec28843
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,52-426,66); use=FStar.List.Tot.Properties.fsti(426,52-426,66)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_99d3dc5e400f77bf5de78928eec28843))
  :named kinding_Tm_arrow_99d3dc5e400f77bf5de78928eec28843))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.List.Tot.Properties.sorted@tok @u0) @x1) @x2)
       (FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.List.Tot.Properties.sorted@tok @u0) @x1) @x2))
      :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
      :qid token_correspondence_FStar.List.Tot.Properties.sorted.1))
    :pattern ((FStar.List.Tot.Properties.sorted@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Properties.sorted))
  :named token_correspondence_FStar.List.Tot.Properties.sorted))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
     (HasType
      (FStar.List.Tot.Properties.sorted.fuel_instrumented @u0 @u1 @x2 @x3)
      (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u1 @x2)))
    :pattern ((FStar.List.Tot.Properties.sorted.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Properties.sorted.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,8-426,14); use=FStar.List.Tot.Properties.fsti(426,8-426,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0)))
     (HasType
      (FStar.List.Tot.Properties.sorted @u0 @x1 @x2)
      (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u0 @x1)))
    :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Properties.sorted))
  :named typing_FStar.List.Tot.Properties.sorted))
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
; typing_Tm_abs_ee438e9f848bef4482415294455a8894
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,69-429,41); use=FStar.List.Tot.Properties.fsti(426,69-429,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Fuel))
   (! (HasType
     (Tm_abs_ee438e9f848bef4482415294455a8894 @u0 @x1 @x2 @u3)
     (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u0 @x1))
    :pattern ((Tm_abs_ee438e9f848bef4482415294455a8894 @u0 @x1 @x2 @u3))
    :qid typing_Tm_abs_ee438e9f848bef4482415294455a8894))
  :named typing_Tm_abs_ee438e9f848bef4482415294455a8894))
(push) ;; push{1
; universe local constant
(declare-fun uu___912 () Universe)
; t : Type (Type)
(declare-fun x_3a687551a9f4f63e19f61a624a263456_1 () Term)
; binder_x_3a687551a9f4f63e19f61a624a263456_1
;;; Fact-ids: 
(assert
 (! (HasType x_3a687551a9f4f63e19f61a624a263456_1 (Tm_type uu___912))
  :named binder_x_3a687551a9f4f63e19f61a624a263456_1))
; order : _: t -> _: t -> Prims.bool (_: t -> _: t -> Prims.bool)
(declare-fun x_9e1a9bc576a9b288f56790e93d8706f2_2 () Term)
; _: t -> _: t -> bool
(declare-fun Tm_arrow_76c606f744439db67f74bae1f2935009 (Universe) Term)
; kinding_Tm_arrow_76c606f744439db67f74bae1f2935009
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(28,4-29,24); use=Pulse.Lib.Sort.Merge.Spec.fst(29,10-29,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_76c606f744439db67f74bae1f2935009 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_76c606f744439db67f74bae1f2935009 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_76c606f744439db67f74bae1f2935009))
  :named kinding_Tm_arrow_76c606f744439db67f74bae1f2935009))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(28,4-29,24); use=Pulse.Lib.Sort.Merge.Spec.fst(29,10-29,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_76c606f744439db67f74bae1f2935009 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_76c606f744439db67f74bae1f2935009 @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_76c606f744439db67f74bae1f2935009))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_76c606f744439db67f74bae1f2935009))
; interpretation_Tm_arrow_76c606f744439db67f74bae1f2935009
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(28,4-29,24); use=Pulse.Lib.Sort.Merge.Spec.fst(29,10-29,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_76c606f744439db67f74bae1f2935009 @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(28,4-29,24); use=Pulse.Lib.Sort.Merge.Spec.fst(29,10-29,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_3a687551a9f4f63e19f61a624a263456_1)
          (HasType @x3 x_3a687551a9f4f63e19f61a624a263456_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_76c606f744439db67f74bae1f2935009.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(28,4-29,24); use=Pulse.Lib.Sort.Merge.Spec.fst(29,10-29,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_3a687551a9f4f63e19f61a624a263456_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_76c606f744439db67f74bae1f2935009.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_76c606f744439db67f74bae1f2935009 @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_76c606f744439db67f74bae1f2935009))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_76c606f744439db67f74bae1f2935009))
; binder_x_9e1a9bc576a9b288f56790e93d8706f2_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_9e1a9bc576a9b288f56790e93d8706f2_2
   (Tm_arrow_76c606f744439db67f74bae1f2935009 uu___912))
  :named binder_x_9e1a9bc576a9b288f56790e93d8706f2_2))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_8182d4d3be40236e06c3fa606ca4046b_3 () Term)
; binder_x_8182d4d3be40236e06c3fa606ca4046b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_8182d4d3be40236e06c3fa606ca4046b_3
   (Prims.list uu___912 x_3a687551a9f4f63e19f61a624a263456_1))
  :named binder_x_8182d4d3be40236e06c3fa606ca4046b_3))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_8182d4d3be40236e06c3fa606ca4046b_4 () Term)
; binder_x_8182d4d3be40236e06c3fa606ca4046b_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_8182d4d3be40236e06c3fa606ca4046b_4
   (Prims.list uu___912 x_3a687551a9f4f63e19f61a624a263456_1))
  :named binder_x_8182d4d3be40236e06c3fa606ca4046b_4))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_sorted_append_elim (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_sorted_append_elim@tok (Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Properties.sorted @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.List.Tot.Properties.sorted@tok @u0) @x1) @x2))
    :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
    :qid @kick_partial_app_d4caae10f2034ac3a6e6b322567c06bd))
  :named @kick_partial_app_d4caae10f2034ac3a6e6b322567c06bd))





; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.List.Tot.Properties.sorted order (l1 @ l2) /\
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Properties.sorted order l1 /\ FStar.List.Tot.Properties.sorted order l2 ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l1) /\ ~(Cons? l1 && Nil? l1.tl) /\ ~(Cons? l1 && Cons? l1.tl) ==> Prims.l_False) /\
;       (l1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l1) ==>
;         (forall (b: t). l1 == [b] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Cons? l1 && Nil? l1.tl) ==>
;           (forall (b: t) (b: t) (b: Prims.list t).
;               l1 == b :: b :: b ==>
;               b :: b << l1 /\
;               (forall (any_result: Prims.list t).
;                   l2 == any_result ==>
;                   FStar.List.Tot.Properties.sorted order (b :: b @ l2) /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Properties.sorted order (b :: b) /\
;                       FStar.List.Tot.Properties.sorted order l2 ==>
;                       k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_sorted_append_elim’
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
   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.List.Tot.Properties.sorted@tok uu___912)
           x_3a687551a9f4f63e19f61a624a263456_1)
          x_9e1a9bc576a9b288f56790e93d8706f2_2)
         (FStar.List.Tot.Base.append
          uu___912
          x_3a687551a9f4f63e19f61a624a263456_1
          x_8182d4d3be40236e06c3fa606ca4046b_3
          x_8182d4d3be40236e06c3fa606ca4046b_4)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (or
            label_2
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.List.Tot.Properties.sorted@tok uu___912)
                x_3a687551a9f4f63e19f61a624a263456_1)
               x_9e1a9bc576a9b288f56790e93d8706f2_2)
              x_8182d4d3be40236e06c3fa606ca4046b_3)))
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (or
            label_3
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.List.Tot.Properties.sorted@tok uu___912)
                x_3a687551a9f4f63e19f61a624a263456_1)
               x_9e1a9bc576a9b288f56790e93d8706f2_2)
              x_8182d4d3be40236e06c3fa606ca4046b_4))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
         (and
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (and
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-30,5); use=Pulse.Lib.Sort.Merge.Spec.fst(38,8-38,10)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-30,5); use=Pulse.Lib.Sort.Merge.Spec.fst(38,8-38,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___912
               x_3a687551a9f4f63e19f61a624a263456_1
               x_8182d4d3be40236e06c3fa606ca4046b_3)))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___912
                x_3a687551a9f4f63e19f61a624a263456_1
                x_8182d4d3be40236e06c3fa606ca4046b_3))
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___912
                x_3a687551a9f4f63e19f61a624a263456_1
                (Prims.__proj__Cons__item__tl
                 uu___912
                 x_3a687551a9f4f63e19f61a624a263456_1
                 x_8182d4d3be40236e06c3fa606ca4046b_3)))))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___912
                x_3a687551a9f4f63e19f61a624a263456_1
                x_8182d4d3be40236e06c3fa606ca4046b_3))
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___912
                x_3a687551a9f4f63e19f61a624a263456_1
                (Prims.__proj__Cons__item__tl
                 uu___912
                 x_3a687551a9f4f63e19f61a624a263456_1
                 x_8182d4d3be40236e06c3fa606ca4046b_3))))))
           label_4)
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-39,6); use=Pulse.Lib.Sort.Merge.Spec.fst(38,8-39,6)
           (=
            x_8182d4d3be40236e06c3fa606ca4046b_3
            (Prims.Nil uu___912 x_3a687551a9f4f63e19f61a624a263456_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (not
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-30,5); use=Pulse.Lib.Sort.Merge.Spec.fst(38,8-38,10)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___912
              x_3a687551a9f4f63e19f61a624a263456_1
              x_8182d4d3be40236e06c3fa606ca4046b_3)))
           ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
           (and
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 x_3a687551a9f4f63e19f61a624a263456_1)
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-40,7); use=Pulse.Lib.Sort.Merge.Spec.fst(38,8-40,7)
                (=
                 x_8182d4d3be40236e06c3fa606ca4046b_3
                 (Prims.Cons
                  uu___912
                  x_3a687551a9f4f63e19f61a624a263456_1
                  @x2
                  (Prims.Nil uu___912 x_3a687551a9f4f63e19f61a624a263456_1))))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 Prims.unit)
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                   (ApplyTT @x1 @x3)))
                 :qid @query.6)))
              :qid @query.5))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
             (not
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___912
                 x_3a687551a9f4f63e19f61a624a263456_1
                 x_8182d4d3be40236e06c3fa606ca4046b_3))
               (BoxBool_proj_0
                (Prims.uu___is_Nil
                 uu___912
                 x_3a687551a9f4f63e19f61a624a263456_1
                 (Prims.__proj__Cons__item__tl
                  uu___912
                  x_3a687551a9f4f63e19f61a624a263456_1
                  x_8182d4d3be40236e06c3fa606ca4046b_3)))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 x_3a687551a9f4f63e19f61a624a263456_1)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_3a687551a9f4f63e19f61a624a263456_1)
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___912 x_3a687551a9f4f63e19f61a624a263456_1))
                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,3-41,15); use=Pulse.Lib.Sort.Merge.Spec.fst(38,8-41,15)
                       (=
                        x_8182d4d3be40236e06c3fa606ca4046b_3
                        (Prims.Cons
                         uu___912
                         x_3a687551a9f4f63e19f61a624a263456_1
                         @x2
                         (Prims.Cons uu___912 x_3a687551a9f4f63e19f61a624a263456_1 @x3 @x4))))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                      (and
                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(42,43-42,45)
                       (or
                        label_5
                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(42,43-42,45)
                        (Valid
                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45); use=Pulse.Lib.Sort.Merge.Spec.fst(42,43-42,45)
                         (Prims.precedes
                          uu___912
                          uu___912
                          (Prims.list uu___912 x_3a687551a9f4f63e19f61a624a263456_1)
                          (Prims.list uu___912 x_3a687551a9f4f63e19f61a624a263456_1)
                          (Prims.Cons uu___912 x_3a687551a9f4f63e19f61a624a263456_1 @x3 @x4)
                          x_8182d4d3be40236e06c3fa606ca4046b_3)))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Prims.list uu___912 x_3a687551a9f4f63e19f61a624a263456_1))
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(30,6-30,8); use=Pulse.Lib.Sort.Merge.Spec.fst(38,2-42,45)
                           (= x_8182d4d3be40236e06c3fa606ca4046b_4 @x5))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                          (and
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                           (or
                            label_6
                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                            (BoxBool_proj_0
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.List.Tot.Properties.sorted@tok uu___912)
                                x_3a687551a9f4f63e19f61a624a263456_1)
                               x_9e1a9bc576a9b288f56790e93d8706f2_2)
                              (FStar.List.Tot.Base.append
                               uu___912
                               x_3a687551a9f4f63e19f61a624a263456_1
                               (Prims.Cons uu___912 x_3a687551a9f4f63e19f61a624a263456_1 @x3 @x4)
                               x_8182d4d3be40236e06c3fa606ca4046b_4))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.unit)
                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                               (BoxBool_proj_0
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.List.Tot.Properties.sorted@tok uu___912)
                                   x_3a687551a9f4f63e19f61a624a263456_1)
                                  x_9e1a9bc576a9b288f56790e93d8706f2_2)
                                 (Prims.Cons uu___912 x_3a687551a9f4f63e19f61a624a263456_1 @x3 @x4)))
                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                               (BoxBool_proj_0
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.List.Tot.Properties.sorted@tok uu___912)
                                   x_3a687551a9f4f63e19f61a624a263456_1)
                                  x_9e1a9bc576a9b288f56790e93d8706f2_2)
                                 x_8182d4d3be40236e06c3fa606ca4046b_4)))
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(42,4-42,27)
                               (ApplyTT @x1 @x6)))
                             :qid @query.11))))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.list_sorted_append_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1379 () Universe)
; t : Type (Type)
(declare-fun x_61b9551c6a05b3cc9ef7741611a85607_1 () Term)
; binder_x_61b9551c6a05b3cc9ef7741611a85607_1
;;; Fact-ids: 
(assert
 (! (HasType x_61b9551c6a05b3cc9ef7741611a85607_1 (Tm_type uu___1379))
  :named binder_x_61b9551c6a05b3cc9ef7741611a85607_1))
; order : _: t -> _: t -> Prims.bool (_: t -> _: t -> Prims.bool)
(declare-fun x_ade1b30da3627cc6363446c96cc6a2ee_2 () Term)
; _: t -> _: t -> bool
(declare-fun Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d (Universe) Term)
; kinding_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(45,4-46,24); use=Pulse.Lib.Sort.Merge.Spec.fst(46,10-46,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d))
  :named kinding_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(45,4-46,24); use=Pulse.Lib.Sort.Merge.Spec.fst(46,10-46,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d))
; interpretation_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(45,4-46,24); use=Pulse.Lib.Sort.Merge.Spec.fst(46,10-46,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(45,4-46,24); use=Pulse.Lib.Sort.Merge.Spec.fst(46,10-46,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_61b9551c6a05b3cc9ef7741611a85607_1)
          (HasType @x3 x_61b9551c6a05b3cc9ef7741611a85607_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(45,4-46,24); use=Pulse.Lib.Sort.Merge.Spec.fst(46,10-46,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_61b9551c6a05b3cc9ef7741611a85607_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d))
; binder_x_ade1b30da3627cc6363446c96cc6a2ee_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_ade1b30da3627cc6363446c96cc6a2ee_2
   (Tm_arrow_a8589292b2ceaa1bce23f16fd2163a3d uu___1379))
  :named binder_x_ade1b30da3627cc6363446c96cc6a2ee_2))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_277651d6593ee88944694d6b4333f25c_3 () Term)
; binder_x_277651d6593ee88944694d6b4333f25c_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_277651d6593ee88944694d6b4333f25c_3
   (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))
  :named binder_x_277651d6593ee88944694d6b4333f25c_3))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_277651d6593ee88944694d6b4333f25c_4 () Term)
; binder_x_277651d6593ee88944694d6b4333f25c_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_277651d6593ee88944694d6b4333f25c_4
   (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))
  :named binder_x_277651d6593ee88944694d6b4333f25c_4))
; l3 : Prims.list t (Prims.list t)
(declare-fun x_277651d6593ee88944694d6b4333f25c_5 () Term)
; binder_x_277651d6593ee88944694d6b4333f25c_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_277651d6593ee88944694d6b4333f25c_5
   (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))
  :named binder_x_277651d6593ee88944694d6b4333f25c_5))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Lib.Sort.Merge.Spec.list_sorted_append_chunk_intro
 (Universe Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_sorted_append_chunk_intro@tok (Universe) Term)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Properties.sorted @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.List.Tot.Properties.sorted@tok @u0) @x1) @x2))
    :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
    :qid @kick_partial_app_9cdaa5c1b0f8e5130ae9a3052f4215b7))
  :named @kick_partial_app_9cdaa5c1b0f8e5130ae9a3052f4215b7))





; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.List.Tot.Properties.sorted order (l1 @ l2) /\
;   FStar.List.Tot.Properties.sorted order (l2 @ l3) /\ Cons? l2 /\
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Properties.sorted order (l1 @ l2 @ l3) ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l1) /\ ~(Cons? l1 && Nil? l1.tl) /\ ~(Cons? l1) ==> Prims.l_False) /\
;       (l1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l1) ==>
;         (forall (b: t). l1 == [b] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Cons? l1 && Nil? l1.tl) ==>
;           (forall (b: t) (b: Prims.list t).
;               l1 == b :: b ==>
;               b << l1 /\
;               (forall (any_result: Prims.list t).
;                   l3 == any_result ==>
;                   FStar.List.Tot.Properties.sorted order (b @ l2) /\
;                   FStar.List.Tot.Properties.sorted order (l2 @ l3) /\ Cons? l2 /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Properties.sorted order (b @ l2 @ l3) ==> k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_sorted_append_chunk_intro’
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
   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.List.Tot.Properties.sorted@tok uu___1379)
           x_61b9551c6a05b3cc9ef7741611a85607_1)
          x_ade1b30da3627cc6363446c96cc6a2ee_2)
         (FStar.List.Tot.Base.append
          uu___1379
          x_61b9551c6a05b3cc9ef7741611a85607_1
          x_277651d6593ee88944694d6b4333f25c_3
          x_277651d6593ee88944694d6b4333f25c_4)))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.List.Tot.Properties.sorted@tok uu___1379)
           x_61b9551c6a05b3cc9ef7741611a85607_1)
          x_ade1b30da3627cc6363446c96cc6a2ee_2)
         (FStar.List.Tot.Base.append
          uu___1379
          x_61b9551c6a05b3cc9ef7741611a85607_1
          x_277651d6593ee88944694d6b4333f25c_4
          x_277651d6593ee88944694d6b4333f25c_5)))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         uu___1379
         x_61b9551c6a05b3cc9ef7741611a85607_1
         x_277651d6593ee88944694d6b4333f25c_4))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(54,11-56,3); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (or
            label_2
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(54,11-56,3); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.List.Tot.Properties.sorted@tok uu___1379)
                x_61b9551c6a05b3cc9ef7741611a85607_1)
               x_ade1b30da3627cc6363446c96cc6a2ee_2)
              (FStar.List.Tot.Base.append
               uu___1379
               x_61b9551c6a05b3cc9ef7741611a85607_1
               x_277651d6593ee88944694d6b4333f25c_3
               (FStar.List.Tot.Base.append
                uu___1379
                x_61b9551c6a05b3cc9ef7741611a85607_1
                x_277651d6593ee88944694d6b4333f25c_4
                x_277651d6593ee88944694d6b4333f25c_5))))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
         (and
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (and
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-47,5); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-58,10)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-47,5); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-58,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___1379
               x_61b9551c6a05b3cc9ef7741611a85607_1
               x_277651d6593ee88944694d6b4333f25c_3)))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___1379
                x_61b9551c6a05b3cc9ef7741611a85607_1
                x_277651d6593ee88944694d6b4333f25c_3))
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___1379
                x_61b9551c6a05b3cc9ef7741611a85607_1
                (Prims.__proj__Cons__item__tl
                 uu___1379
                 x_61b9551c6a05b3cc9ef7741611a85607_1
                 x_277651d6593ee88944694d6b4333f25c_3)))))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-47,5); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-58,10)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-47,5); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-58,10)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___1379
               x_61b9551c6a05b3cc9ef7741611a85607_1
               x_277651d6593ee88944694d6b4333f25c_3))))
           label_3)
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-59,6); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-59,6)
           (=
            x_277651d6593ee88944694d6b4333f25c_3
            (Prims.Nil uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (not
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-47,5); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-58,10)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___1379
              x_61b9551c6a05b3cc9ef7741611a85607_1
              x_277651d6593ee88944694d6b4333f25c_3)))
           ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
           (and
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 x_61b9551c6a05b3cc9ef7741611a85607_1)
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-60,7); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-60,7)
                (=
                 x_277651d6593ee88944694d6b4333f25c_3
                 (Prims.Cons
                  uu___1379
                  x_61b9551c6a05b3cc9ef7741611a85607_1
                  @x2
                  (Prims.Nil uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 Prims.unit)
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
                   (ApplyTT @x1 @x3)))
                 :qid @query.6)))
              :qid @query.5))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
             (not
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
              (and
               (BoxBool_proj_0
                (Prims.uu___is_Cons
                 uu___1379
                 x_61b9551c6a05b3cc9ef7741611a85607_1
                 x_277651d6593ee88944694d6b4333f25c_3))
               (BoxBool_proj_0
                (Prims.uu___is_Nil
                 uu___1379
                 x_61b9551c6a05b3cc9ef7741611a85607_1
                 (Prims.__proj__Cons__item__tl
                  uu___1379
                  x_61b9551c6a05b3cc9ef7741611a85607_1
                  x_277651d6593ee88944694d6b4333f25c_3)))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 x_61b9551c6a05b3cc9ef7741611a85607_1)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,3-61,12); use=Pulse.Lib.Sort.Merge.Spec.fst(58,8-61,12)
                    (=
                     x_277651d6593ee88944694d6b4333f25c_3
                     (Prims.Cons uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1 @x2 @x3)))
                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
                   (and
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(61,60-61,62)
                    (or
                     label_4
                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(61,60-61,62)
                     (Valid
                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62); use=Pulse.Lib.Sort.Merge.Spec.fst(61,60-61,62)
                      (Prims.precedes
                       uu___1379
                       uu___1379
                       (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1)
                       (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1)
                       @x3
                       x_277651d6593ee88944694d6b4333f25c_3)))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Prims.list uu___1379 x_61b9551c6a05b3cc9ef7741611a85607_1))
                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(47,9-47,11); use=Pulse.Lib.Sort.Merge.Spec.fst(58,2-61,62)
                        (= x_277651d6593ee88944694d6b4333f25c_5 @x4))
                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                       (and
                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                        (or
                         label_5
                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                         (BoxBool_proj_0
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.List.Tot.Properties.sorted@tok uu___1379)
                             x_61b9551c6a05b3cc9ef7741611a85607_1)
                            x_ade1b30da3627cc6363446c96cc6a2ee_2)
                           (FStar.List.Tot.Base.append
                            uu___1379
                            x_61b9551c6a05b3cc9ef7741611a85607_1
                            @x3
                            x_277651d6593ee88944694d6b4333f25c_4))))
                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                        (or
                         label_6
                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                         (BoxBool_proj_0
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.List.Tot.Properties.sorted@tok uu___1379)
                             x_61b9551c6a05b3cc9ef7741611a85607_1)
                            x_ade1b30da3627cc6363446c96cc6a2ee_2)
                           (FStar.List.Tot.Base.append
                            uu___1379
                            x_61b9551c6a05b3cc9ef7741611a85607_1
                            x_277651d6593ee88944694d6b4333f25c_4
                            x_277651d6593ee88944694d6b4333f25c_5))))
                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                        (or
                         label_7
                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                         (BoxBool_proj_0
                          (Prims.uu___is_Cons
                           uu___1379
                           x_61b9551c6a05b3cc9ef7741611a85607_1
                           x_277651d6593ee88944694d6b4333f25c_4)))
                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Prims.unit)
                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(54,11-56,3); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                            (BoxBool_proj_0
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.List.Tot.Properties.sorted@tok uu___1379)
                                x_61b9551c6a05b3cc9ef7741611a85607_1)
                               x_ade1b30da3627cc6363446c96cc6a2ee_2)
                              (FStar.List.Tot.Base.append
                               uu___1379
                               x_61b9551c6a05b3cc9ef7741611a85607_1
                               @x3
                               (FStar.List.Tot.Base.append
                                uu___1379
                                x_61b9551c6a05b3cc9ef7741611a85607_1
                                x_277651d6593ee88944694d6b4333f25c_4
                                x_277651d6593ee88944694d6b4333f25c_5)))))
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(61,16-61,46)
                            (ApplyTT @x1 @x5)))
                          :qid @query.10))))
                      :qid @query.9))))
                  :qid @query.8)))
               :qid @query.7)))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.list_sorted_append_chunk_intro, 1)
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
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
(declare-fun uu___1472 () Universe)
; t : Type (Type)
(declare-fun x_a8cdd3591b01b45468088ec1202d6f8e_1 () Term)
; binder_x_a8cdd3591b01b45468088ec1202d6f8e_1
;;; Fact-ids: 
(assert
 (! (HasType x_a8cdd3591b01b45468088ec1202d6f8e_1 (Tm_type uu___1472))
  :named binder_x_a8cdd3591b01b45468088ec1202d6f8e_1))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_3eeabd692f81af631cfc6a0101e2717e_2 () Term)
; binder_x_3eeabd692f81af631cfc6a0101e2717e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3eeabd692f81af631cfc6a0101e2717e_2
   (Prims.list uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1))
  :named binder_x_3eeabd692f81af631cfc6a0101e2717e_2))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_3eeabd692f81af631cfc6a0101e2717e_3 () Term)
; binder_x_3eeabd692f81af631cfc6a0101e2717e_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3eeabd692f81af631cfc6a0101e2717e_3
   (Prims.list uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1))
  :named binder_x_3eeabd692f81af631cfc6a0101e2717e_3))
; i : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_4 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_4 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_index_append_r (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_index_append_r@tok (Universe) Term)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,53); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e))
  :named refinement_kinding_Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,53); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_a8cdd3591b01b45468088ec1202d6f8e_1
         (FStar.List.Tot.Base.append
          @u2
          x_a8cdd3591b01b45468088ec1202d6f8e_1
          x_3eeabd692f81af631cfc6a0101e2717e_2
          x_3eeabd692f81af631cfc6a0101e2717e_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e @u2)))
    :qid refinement_interpretation_Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e))
  :named refinement_interpretation_Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e))
; haseq for Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,53); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e @u0))))
    :qid haseqTm_refine_82c0d50d340cd2d57a361ff329eeaa8e))
  :named haseqTm_refine_82c0d50d340cd2d57a361ff329eeaa8e))
; Encoding query formula : (forall (_: Prims.squash (i < FStar.List.Tot.Base.length l2)).
;     (* - Could not prove post-condition *)
;     FStar.List.Tot.Base.length (l1 @ l2) ==
;     FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 ==>
;     FStar.List.Tot.Base.length l1 + i >= 0 /\
;     FStar.List.Tot.Base.length l1 + i < FStar.List.Tot.Base.length (l1 @ l2) /\
;     (forall (return_val: i: Prims.nat{i < FStar.List.Tot.Base.length (l1 @ l2)}).
;         return_val == FStar.List.Tot.Base.length l1 + i ==>
;         (forall (any_result: t).
;             FStar.List.Tot.Base.index (l1 @ l2) (FStar.List.Tot.Base.length l1 + i) == any_result ==>
;             i < FStar.List.Tot.Base.length l2))) /\
; (forall (p: Prims.pure_post Prims.unit).
;     i < FStar.List.Tot.Base.length l2 /\
;     (forall (pure_result: Prims.unit).
;         FStar.List.Tot.Base.length (l1 @ l2) ==
;         FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 /\
;         FStar.List.Tot.Base.index (l1 @ l2) (FStar.List.Tot.Base.length l1 + i) ==
;         FStar.List.Tot.Base.index l2 i ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? l1) /\ ~(Cons? l1) ==> Prims.l_False) /\
;         (l1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? l1) ==>
;           (forall (b: t) (b: Prims.list t).
;               l1 == b :: b ==>
;               b << l1 /\
;               (forall (any_result: Prims.nat).
;                   i == any_result ==>
;                   i < FStar.List.Tot.Base.length l2 /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.length (b @ l2) ==
;                       FStar.List.Tot.Base.length b + FStar.List.Tot.Base.length l2 /\
;                       FStar.List.Tot.Base.index (b @ l2) (FStar.List.Tot.Base.length b + i) ==
;                       FStar.List.Tot.Base.index l2 i ==>
;                       k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_index_append_r’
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
    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.squash
          (Prims.b2t
           (Prims.op_LessThan
            x_bb4e1c9af0265270f8e7a5f250f730e2_4
            (FStar.List.Tot.Base.length
             uu___1472
             x_a8cdd3591b01b45468088ec1202d6f8e_1
             x_3eeabd692f81af631cfc6a0101e2717e_3)))))
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(69,11-69,93); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
        (=
         (FStar.List.Tot.Base.length
          uu___1472
          x_a8cdd3591b01b45468088ec1202d6f8e_1
          (FStar.List.Tot.Base.append
           uu___1472
           x_a8cdd3591b01b45468088ec1202d6f8e_1
           x_3eeabd692f81af631cfc6a0101e2717e_2
           x_3eeabd692f81af631cfc6a0101e2717e_3))
         (Prims.op_Addition
          (FStar.List.Tot.Base.length
           uu___1472
           x_a8cdd3591b01b45468088ec1202d6f8e_1
           x_3eeabd692f81af631cfc6a0101e2717e_2)
          (FStar.List.Tot.Base.length
           uu___1472
           x_a8cdd3591b01b45468088ec1202d6f8e_1
           x_3eeabd692f81af631cfc6a0101e2717e_3))))
       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
       (and
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(70,43-70,67)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
         (>=
          (BoxInt_proj_0
           (Prims.op_Addition
            (FStar.List.Tot.Base.length
             uu___1472
             x_a8cdd3591b01b45468088ec1202d6f8e_1
             x_3eeabd692f81af631cfc6a0101e2717e_2)
            x_bb4e1c9af0265270f8e7a5f250f730e2_4))
          (BoxInt_proj_0 (BoxInt 0))))
        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(70,43-70,67)
        (or
         label_2
         ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
         (<
          (BoxInt_proj_0
           (Prims.op_Addition
            (FStar.List.Tot.Base.length
             uu___1472
             x_a8cdd3591b01b45468088ec1202d6f8e_1
             x_3eeabd692f81af631cfc6a0101e2717e_2)
            x_bb4e1c9af0265270f8e7a5f250f730e2_4))
          (BoxInt_proj_0
           (FStar.List.Tot.Base.length
            uu___1472
            x_a8cdd3591b01b45468088ec1202d6f8e_1
            (FStar.List.Tot.Base.append
             uu___1472
             x_a8cdd3591b01b45468088ec1202d6f8e_1
             x_3eeabd692f81af631cfc6a0101e2717e_2
             x_3eeabd692f81af631cfc6a0101e2717e_3)))))
        ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (Tm_refine_82c0d50d340cd2d57a361ff329eeaa8e uu___1472))
            ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (=
             @x1
             (Prims.op_Addition
              (FStar.List.Tot.Base.length
               uu___1472
               x_a8cdd3591b01b45468088ec1202d6f8e_1
               x_3eeabd692f81af631cfc6a0101e2717e_2)
              x_bb4e1c9af0265270f8e7a5f250f730e2_4)))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 x_a8cdd3591b01b45468088ec1202d6f8e_1)
               ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
               (=
                (FStar.List.Tot.Base.index
                 uu___1472
                 x_a8cdd3591b01b45468088ec1202d6f8e_1
                 (FStar.List.Tot.Base.append
                  uu___1472
                  x_a8cdd3591b01b45468088ec1202d6f8e_1
                  x_3eeabd692f81af631cfc6a0101e2717e_2
                  x_3eeabd692f81af631cfc6a0101e2717e_3)
                 (Prims.op_Addition
                  (FStar.List.Tot.Base.length
                   uu___1472
                   x_a8cdd3591b01b45468088ec1202d6f8e_1
                   x_3eeabd692f81af631cfc6a0101e2717e_2)
                  x_bb4e1c9af0265270f8e7a5f250f730e2_4))
                @x2))
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(66,3-66,4)
              (or
               label_3
               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
               (<
                (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                (BoxInt_proj_0
                 (FStar.List.Tot.Base.length
                  uu___1472
                  x_a8cdd3591b01b45468088ec1202d6f8e_1
                  x_3eeabd692f81af631cfc6a0101e2717e_3)))))
             :qid @query.2)))
          :qid @query.1))))
      :qid @query))
    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(68,12-68,34); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
        (<
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___1472
           x_a8cdd3591b01b45468088ec1202d6f8e_1
           x_3eeabd692f81af631cfc6a0101e2717e_3)))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_4 (HasType @x1 Prims.unit))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(69,11-69,93); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (or
             label_5
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(69,11-69,93); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
             (=
              (FStar.List.Tot.Base.length
               uu___1472
               x_a8cdd3591b01b45468088ec1202d6f8e_1
               (FStar.List.Tot.Base.append
                uu___1472
                x_a8cdd3591b01b45468088ec1202d6f8e_1
                x_3eeabd692f81af631cfc6a0101e2717e_2
                x_3eeabd692f81af631cfc6a0101e2717e_3))
              (Prims.op_Addition
               (FStar.List.Tot.Base.length
                uu___1472
                x_a8cdd3591b01b45468088ec1202d6f8e_1
                x_3eeabd692f81af631cfc6a0101e2717e_2)
               (FStar.List.Tot.Base.length
                uu___1472
                x_a8cdd3591b01b45468088ec1202d6f8e_1
                x_3eeabd692f81af631cfc6a0101e2717e_3))))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(70,4-70,90); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (or
             label_6
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(70,4-70,90); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
             (=
              (FStar.List.Tot.Base.index
               uu___1472
               x_a8cdd3591b01b45468088ec1202d6f8e_1
               (FStar.List.Tot.Base.append
                uu___1472
                x_a8cdd3591b01b45468088ec1202d6f8e_1
                x_3eeabd692f81af631cfc6a0101e2717e_2
                x_3eeabd692f81af631cfc6a0101e2717e_3)
               (Prims.op_Addition
                (FStar.List.Tot.Base.length
                 uu___1472
                 x_a8cdd3591b01b45468088ec1202d6f8e_1
                 x_3eeabd692f81af631cfc6a0101e2717e_2)
                x_bb4e1c9af0265270f8e7a5f250f730e2_4))
              (FStar.List.Tot.Base.index
               uu___1472
               x_a8cdd3591b01b45468088ec1202d6f8e_1
               x_3eeabd692f81af631cfc6a0101e2717e_3
               x_bb4e1c9af0265270f8e7a5f250f730e2_4))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
             (ApplyTT @x0 @x1)))
          :qid @query.4)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.6)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
          (and
           (implies
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-65,5); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-73,10)
            (and
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-65,5); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-73,10)
             (not
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-65,5); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-73,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___1472
                x_a8cdd3591b01b45468088ec1202d6f8e_1
                x_3eeabd692f81af631cfc6a0101e2717e_2)))
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-65,5); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-73,10)
             (not
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-65,5); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-73,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___1472
                x_a8cdd3591b01b45468088ec1202d6f8e_1
                x_3eeabd692f81af631cfc6a0101e2717e_2))))
            label_7)
           (implies
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-74,6); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-74,6)
            (=
             x_3eeabd692f81af631cfc6a0101e2717e_2
             (Prims.Nil uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
                (ApplyTT @x1 @x2)))
              :qid @query.7)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-65,5); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-73,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___1472
               x_a8cdd3591b01b45468088ec1202d6f8e_1
               x_3eeabd692f81af631cfc6a0101e2717e_2)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_a8cdd3591b01b45468088ec1202d6f8e_1)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1))
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(65,3-75,10); use=Pulse.Lib.Sort.Merge.Spec.fst(73,8-75,10)
                   (=
                    x_3eeabd692f81af631cfc6a0101e2717e_2
                    (Prims.Cons uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1 @x2 @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
                  (and
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(75,39-75,40)
                   (or
                    label_8
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(75,39-75,40)
                    (Valid
                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(75,39-75,40)
                     (Prims.precedes
                      uu___1472
                      uu___1472
                      (Prims.list uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1)
                      (Prims.list uu___1472 x_a8cdd3591b01b45468088ec1202d6f8e_1)
                      @x3
                      x_3eeabd692f81af631cfc6a0101e2717e_2)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.nat)
                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(66,3-66,4); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
                       (= x_bb4e1c9af0265270f8e7a5f250f730e2_4 @x4))
                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                      (and
                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(68,12-68,34); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                       (or
                        label_9
                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(68,12-68,34); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                        (<
                         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_4)
                         (BoxInt_proj_0
                          (FStar.List.Tot.Base.length
                           uu___1472
                           x_a8cdd3591b01b45468088ec1202d6f8e_1
                           x_3eeabd692f81af631cfc6a0101e2717e_3))))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.unit)
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(69,11-69,93); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                           (=
                            (FStar.List.Tot.Base.length
                             uu___1472
                             x_a8cdd3591b01b45468088ec1202d6f8e_1
                             (FStar.List.Tot.Base.append
                              uu___1472
                              x_a8cdd3591b01b45468088ec1202d6f8e_1
                              @x3
                              x_3eeabd692f81af631cfc6a0101e2717e_3))
                            (Prims.op_Addition
                             (FStar.List.Tot.Base.length
                              uu___1472
                              x_a8cdd3591b01b45468088ec1202d6f8e_1
                              @x3)
                             (FStar.List.Tot.Base.length
                              uu___1472
                              x_a8cdd3591b01b45468088ec1202d6f8e_1
                              x_3eeabd692f81af631cfc6a0101e2717e_3)))
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(70,4-70,90); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                           (=
                            (FStar.List.Tot.Base.index
                             uu___1472
                             x_a8cdd3591b01b45468088ec1202d6f8e_1
                             (FStar.List.Tot.Base.append
                              uu___1472
                              x_a8cdd3591b01b45468088ec1202d6f8e_1
                              @x3
                              x_3eeabd692f81af631cfc6a0101e2717e_3)
                             (Prims.op_Addition
                              (FStar.List.Tot.Base.length
                               uu___1472
                               x_a8cdd3591b01b45468088ec1202d6f8e_1
                               @x3)
                              x_bb4e1c9af0265270f8e7a5f250f730e2_4))
                            (FStar.List.Tot.Base.index
                             uu___1472
                             x_a8cdd3591b01b45468088ec1202d6f8e_1
                             x_3eeabd692f81af631cfc6a0101e2717e_3
                             x_bb4e1c9af0265270f8e7a5f250f730e2_4)))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(75,14-75,33)
                           (ApplyTT @x1 @x5)))
                         :qid @query.11))))
                     :qid @query.10))))
                 :qid @query.9)))
              :qid @query.8)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.list_index_append_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1472 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(66,3-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(66,3-75,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0))
  :named refinement_kinding_Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(66,3-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(66,3-75,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
      (Valid
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40)
       (Prims.precedes @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x4) @x5 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0))
  :named refinement_interpretation_Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0))
; haseq for Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(66,3-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(66,3-75,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_29eee4e14e458fd1c5fc2805dbe58ef0))
  :named haseqTm_refine_29eee4e14e458fd1c5fc2805dbe58ef0))
(declare-fun Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,53); use=Pulse.Lib.Sort.Merge.Spec.fst(70,13-70,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f))
  :named refinement_kinding_Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,53); use=Pulse.Lib.Sort.Merge.Spec.fst(70,13-70,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(70,13-70,18)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length @u2 @x3 (FStar.List.Tot.Base.append @u2 @x3 @x4 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f))
  :named refinement_interpretation_Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f))
; haseq for Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-89,53); use=Pulse.Lib.Sort.Merge.Spec.fst(70,13-70,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_dbccddb7d5ad508db0aae23c6e5c760f))
  :named haseqTm_refine_dbccddb7d5ad508db0aae23c6e5c760f))
; Encoding query formula : forall (t: Type)
;   (l1: Prims.list t)
;   (l2: Prims.list t)
;   (i: Prims.nat)
;   (t: Type)
;   (l1: Prims.list t)
;   (l2: Prims.list t)
;   (i: Prims.nat{l1 << l1})
;   (_: Prims.squash (i < FStar.List.Tot.Base.length l2)).
;   (* - Could not prove post-condition *)
;   FStar.List.Tot.Base.length (l1 @ l2) ==
;   FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 ==>
;   FStar.List.Tot.Base.length l1 + i >= 0 /\
;   FStar.List.Tot.Base.length l1 + i < FStar.List.Tot.Base.length (l1 @ l2) /\
;   (forall (return_val: i: Prims.nat{i < FStar.List.Tot.Base.length (l1 @ l2)}).
;       return_val == FStar.List.Tot.Base.length l1 + i ==>
;       (forall (any_result: t).
;           FStar.List.Tot.Base.index (l1 @ l2) (FStar.List.Tot.Base.length l1 + i) == any_result ==>
;           l1 << l1 ==> i < FStar.List.Tot.Base.length l2))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_index_append_r’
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
   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(63,0-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(63,0-75,40)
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
       (HasType @x0 (Tm_type uu___1472))
       (HasType @x1 (Prims.list uu___1472 @x0))
       (HasType @x2 (Prims.list uu___1472 @x0))
       (HasType @x3 Prims.nat)
       (HasType @x4 (Tm_type uu___1472))
       (HasType @x5 (Prims.list uu___1472 @x4))
       (HasType @x6 (Prims.list uu___1472 @x4))
       (HasType @x7 (Tm_refine_29eee4e14e458fd1c5fc2805dbe58ef0 uu___1472 @x4 @x0 @x5 @x1))
       (HasType
        @x8
        (Prims.squash
         (Prims.b2t (Prims.op_LessThan @x7 (FStar.List.Tot.Base.length uu___1472 @x4 @x6)))))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(69,11-69,93); use=Pulse.Lib.Sort.Merge.Spec.fst(69,11-69,93)
       (=
        (FStar.List.Tot.Base.length uu___1472 @x4 (FStar.List.Tot.Base.append uu___1472 @x4 @x5 @x6))
        (Prims.op_Addition
         (FStar.List.Tot.Base.length uu___1472 @x4 @x5)
         (FStar.List.Tot.Base.length uu___1472 @x4 @x6))))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(69,11-70,90)
      (and
       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(70,43-70,67)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(70,43-70,67)
        (>=
         (BoxInt_proj_0 (Prims.op_Addition (FStar.List.Tot.Base.length uu___1472 @x4 @x5) @x7))
         (BoxInt_proj_0 (BoxInt 0))))
       ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(70,43-70,67)
       (or
        label_2
        ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(70,43-70,67)
        (<
         (BoxInt_proj_0 (Prims.op_Addition (FStar.List.Tot.Base.length uu___1472 @x4 @x5) @x7))
         (BoxInt_proj_0
          (FStar.List.Tot.Base.length
           uu___1472
           @x4
           (FStar.List.Tot.Base.append uu___1472 @x4 @x5 @x6)))))
       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(69,11-70,90)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 (Tm_refine_dbccddb7d5ad508db0aae23c6e5c760f uu___1472 @x4 @x5 @x6))
           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(69,11-70,90)
           (= @x9 (Prims.op_Addition (FStar.List.Tot.Base.length uu___1472 @x4 @x5) @x7)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(69,11-70,90)
          (forall ((@x10 Term))
           (! (implies
             (and
              (HasType @x10 @x4)
              ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Sort.Merge.Spec.fst(69,11-70,90)
              (=
               (FStar.List.Tot.Base.index
                uu___1472
                @x4
                (FStar.List.Tot.Base.append uu___1472 @x4 @x5 @x6)
                (Prims.op_Addition (FStar.List.Tot.Base.length uu___1472 @x4 @x5) @x7))
               @x10)
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(70,89-70,90)
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(70,89-70,90)
              (Valid
               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(73,2-75,40); use=Pulse.Lib.Sort.Merge.Spec.fst(70,89-70,90)
               (Prims.precedes
                uu___1472
                uu___1472
                (Prims.list uu___1472 @x4)
                (Prims.list uu___1472 @x0)
                @x5
                @x1)))
             ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(70,89-70,90)
             (or
              label_3
              ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=Pulse.Lib.Sort.Merge.Spec.fst(70,89-70,90)
              (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.List.Tot.Base.length uu___1472 @x4 @x6)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.list_index_append_r, 2)
; STATUS: unsat
