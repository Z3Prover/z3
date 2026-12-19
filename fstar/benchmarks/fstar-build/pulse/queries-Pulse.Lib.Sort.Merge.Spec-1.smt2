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

(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.memP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At@tok (Universe) Term)
(declare-fun FStar.List.Tot.Properties.sorted (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Properties.sorted.fuel_instrumented (Fuel Universe Term Term) Term)
; Token for fuel-instrumented partial applications
(declare-fun FStar.List.Tot.Properties.sorted.fuel_instrumented_token (Universe) Term)
(declare-fun FStar.List.Tot.Properties.sorted@tok (Universe) Term)
(declare-fun FStar.List.Tot.Properties.total_order (Universe Term Term) Term)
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
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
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
(declare-fun Pulse.Lib.Sort.Merge.Spec.spec_merge (Universe Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented
 (Fuel Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_4af9ce3a6746bff05bf08bc332a892f5 (Term Universe Term Term) Term)
(declare-fun Tm_abs_50d7720ebdf33252e1fb372e7c12759a (Term Universe Term Term) Term)
(declare-fun Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 (Term Universe Term) Term)
(declare-fun Tm_abs_9f468de1cd75ee5f1f0727648a483410 (Term Universe Term Term) Term)
(declare-fun Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 (Term Universe Term) Term)
(declare-fun Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 (Term Universe Term) Term)
(declare-fun Tm_abs_ee438e9f848bef4482415294455a8894 (Universe Term Term Fuel) Term)
(declare-fun Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 (Term Universe Term) Term)
; f: (_: a -> _: a -> Prims.bool) -> _: Prims.list a -> Prims.bool
(declare-fun Tm_arrow_065cb69b9479c861851618481e706d0f (Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a -> _: a -> Prims.int
(declare-fun Tm_arrow_8f815847576b06a4541db89ea75d8ba6 (Term Universe) Term)
; _: Prims.list a -> Prims.bool
(declare-fun Tm_arrow_99d3dc5e400f77bf5de78928eec28843 (Universe Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; l: Prims.list 'a -> acc: Prims.list 'a -> Prims.list 'a
(declare-fun Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 (Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_970b98d67fd2a0b3285034a53e768a79 (Term Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.spec_merge; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5)
     (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @fuel_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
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
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.spec_merge; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6)
     (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern
     ((Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_irrelevance_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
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
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_At; Namespace FStar.Tactics.V2.Derived
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_d846768c805ec64bea82a13212ce005f))
  :named @kick_partial_app_d846768c805ec64bea82a13212ce005f))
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
; interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.2))
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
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
; Equation for FStar.List.Tot.Properties.total_order
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(433,5-433,16); use=FStar.List.Tot.Properties.fsti(433,5-433,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Properties.total_order @u0 @x1 @x2)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.l_Forall @u0 @x1 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u0 @x2))
        (Prims.l_Forall @u0 @x1 (Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x1 @u0 @x2)))
       (Prims.l_Forall @u0 @x1 (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u0 @x2)))
      (Prims.l_Forall @u0 @x1 (Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x1 @u0 @x2))))
    :pattern ((FStar.List.Tot.Properties.total_order @u0 @x1 @x2))
    :qid defn_equation_FStar.List.Tot.Properties.total_order))
  :named defn_equation_FStar.List.Tot.Properties.total_order))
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
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
; Equation for FStar.List.Tot.Properties.total_order
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(433,5-433,16); use=FStar.List.Tot.Properties.fsti(433,5-433,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.List.Tot.Properties.total_order @u0 @x1 @x2))
     ;; def=FStar.List.Tot.Properties.fsti(434,4-437,41); use=FStar.List.Tot.Properties.fsti(434,4-437,41)
     (and
      ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         ;; def=FStar.List.Tot.Properties.fsti(434,15-434,20); use=FStar.List.Tot.Properties.fsti(434,15-434,20)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x3)))
        :qid equation_FStar.List.Tot.Properties.total_order.1))
      ;; def=FStar.List.Tot.Properties.fsti(435,7-435,55); use=FStar.List.Tot.Properties.fsti(435,7-435,55)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 @x1)
          (HasType @x4 @x1)
          ;; def=FStar.List.Tot.Properties.fsti(435,22-435,29); use=FStar.List.Tot.Properties.fsti(435,22-435,29)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
          ;; def=FStar.List.Tot.Properties.fsti(435,33-435,40); use=FStar.List.Tot.Properties.fsti(435,33-435,40)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x3)))
         ;; def=FStar.List.Tot.Properties.fsti(435,46-435,54); use=FStar.List.Tot.Properties.fsti(435,46-435,54)
         (= @x3 @x4))
        :qid equation_FStar.List.Tot.Properties.total_order.2))
      ;; def=FStar.List.Tot.Properties.fsti(436,7-436,56); use=FStar.List.Tot.Properties.fsti(436,7-436,56)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 @x1)
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          ;; def=FStar.List.Tot.Properties.fsti(436,25-436,32); use=FStar.List.Tot.Properties.fsti(436,25-436,32)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
          ;; def=FStar.List.Tot.Properties.fsti(436,36-436,43); use=FStar.List.Tot.Properties.fsti(436,36-436,43)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x5)))
         ;; def=FStar.List.Tot.Properties.fsti(436,48-436,55); use=FStar.List.Tot.Properties.fsti(436,48-436,55)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x5)))
        :qid equation_FStar.List.Tot.Properties.total_order.3))
      ;; def=FStar.List.Tot.Properties.fsti(437,7-437,41); use=FStar.List.Tot.Properties.fsti(437,7-437,41)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         ;; def=FStar.List.Tot.Properties.fsti(437,22-437,40); use=FStar.List.Tot.Properties.fsti(437,22-437,40)
         (or
          ;; def=FStar.List.Tot.Properties.fsti(437,22-437,29); use=FStar.List.Tot.Properties.fsti(437,22-437,29)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
          ;; def=FStar.List.Tot.Properties.fsti(437,33-437,40); use=FStar.List.Tot.Properties.fsti(437,33-437,40)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x3))))
        :qid equation_FStar.List.Tot.Properties.total_order.4))))
    :pattern ((FStar.List.Tot.Properties.total_order @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Properties.total_order))
  :named equation_FStar.List.Tot.Properties.total_order))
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
; Equation for fuel-instrumented recursive function: Pulse.Lib.Sort.Merge.Spec.spec_merge
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.spec_merge; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2))
      (HasType @x5 (Prims.list @u1 @x2))
      (HasType @x6 (Prims.list @u1 @x2)))
     (=
      (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6)
      (let
        ((@lb7
          (FStar.Pervasives.Native.Mktuple2
           @u1
           @u1
           (Prims.list @u1 @x2)
           (Prims.list @u1 @x2)
           @x5
           @x6)))
       (ite
        (and
         (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
         (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))
        (let
          ((@lb8
            (Prims.op_Equality
             Prims.int
             (ApplyTT
              (ApplyTT @x3 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb7)))
              (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))
             (BoxInt 0))))
         (ite
          (= @lb8 (BoxBool true))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           @u1
           Prims.bool
           (Prims.list @u1 @x2)
           (BoxBool false)
           (FStar.List.Tot.Base.append @u1 @x2 @x4 (FStar.List.Tot.Base.append @u1 @x2 @x5 @x6)))
          (let
            ((@lb9
              (Prims.op_LessThan
               (ApplyTT
                (ApplyTT @x3 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb7)))
                (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))
               (BoxInt 0))))
           (ite
            (= @lb9 (BoxBool true))
            (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (FStar.List.Tot.Base.append
              @u1
              @x2
              @x4
              (Prims.Cons
               @u1
               @x2
               (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
               (Prims.Nil @u1 @x2)))
             (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
             @x6)
            (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (FStar.List.Tot.Base.append
              @u1
              @x2
              @x4
              (Prims.Cons
               @u1
               @x2
               (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb7))
               (Prims.Nil @u1 @x2)))
             @x5
             (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))))))
        (ite
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          @u1
          Prims.bool
          (Prims.list @u1 @x2)
          (BoxBool true)
          (FStar.List.Tot.Base.append @u1 @x2 @x4 @x6))
         (ite
          (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_2 @lb7))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           @u1
           Prims.bool
           (Prims.list @u1 @x2)
           (BoxBool true)
           (FStar.List.Tot.Base.append @u1 @x2 @x4 @x5))
          Tm_unit))))))
    :weight 0
    :pattern
     ((Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_with_fuel_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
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
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.op_At@tok @u0) (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0))
    :pattern ((FStar.List.Tot.Base.op_At@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.op_At))
  :named function_token_typing_FStar.List.Tot.Base.op_At))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_970b98d67fd2a0b3285034a53e768a79
;;; Fact-ids: Name FStar.List.Tot.Properties.append_sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(442,19-442,41); use=FStar.List.Tot.Properties.fsti(442,19-442,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x0 @x1))))
    :qid haseqTm_refine_970b98d67fd2a0b3285034a53e768a79))
  :named haseqTm_refine_970b98d67fd2a0b3285034a53e768a79))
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
; interpretation_Tm_abs_4af9ce3a6746bff05bf08bc332a892f5
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(437,18-437,40); use=FStar.List.Tot.Properties.fsti(437,18-437,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_4af9ce3a6746bff05bf08bc332a892f5 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_or
      (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x0))
      (Prims.b2t (ApplyTT (ApplyTT @x3 @x0) @x4))))
    :pattern ((ApplyTT (Tm_abs_4af9ce3a6746bff05bf08bc332a892f5 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_4af9ce3a6746bff05bf08bc332a892f5))
  :named interpretation_Tm_abs_4af9ce3a6746bff05bf08bc332a892f5))
; interpretation_Tm_abs_50d7720ebdf33252e1fb372e7c12759a
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
  :named interpretation_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
; interpretation_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,18-436,55); use=FStar.List.Tot.Properties.fsti(436,18-436,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
  :named interpretation_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
; interpretation_Tm_abs_9f468de1cd75ee5f1f0727648a483410
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(435,18-435,54); use=FStar.List.Tot.Properties.fsti(435,18-435,54)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_9f468de1cd75ee5f1f0727648a483410 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x0))
       (Prims.b2t (ApplyTT (ApplyTT @x3 @x0) @x4)))
      (Prims.eq2 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_9f468de1cd75ee5f1f0727648a483410 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_9f468de1cd75ee5f1f0727648a483410))
  :named interpretation_Tm_abs_9f468de1cd75ee5f1f0727648a483410))
; interpretation_Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(435,18-435,54); use=FStar.List.Tot.Properties.fsti(435,18-435,54)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_9f468de1cd75ee5f1f0727648a483410 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0))
  :named interpretation_Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0))
; interpretation_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x5))
       (Prims.b2t (ApplyTT (ApplyTT @x3 @x5) @x0)))
      (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x0))))
    :pattern ((ApplyTT (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
  :named interpretation_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
; interpretation_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u2 @x3) @x0)
     (Prims.b2t (ApplyTT (ApplyTT @x3 @x0) @x0)))
    :pattern ((ApplyTT (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
  :named interpretation_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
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
; interpretation_Tm_abs_fb6bec97e0e9822aee2a2b4701c99034
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(437,18-437,40); use=FStar.List.Tot.Properties.fsti(437,18-437,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_4af9ce3a6746bff05bf08bc332a892f5 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_fb6bec97e0e9822aee2a2b4701c99034))
  :named interpretation_Tm_abs_fb6bec97e0e9822aee2a2b4701c99034))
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
; kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6
;;; Fact-ids: Name FStar.List.Tot.Base.bool_of_compare; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(519,23-519,51); use=FStar.List.Tot.Base.fst(519,34-520,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
  :named kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
; kinding_Tm_arrow_99d3dc5e400f77bf5de78928eec28843
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,52-426,66); use=FStar.List.Tot.Properties.fsti(426,52-426,66)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_99d3dc5e400f77bf5de78928eec28843 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_99d3dc5e400f77bf5de78928eec28843))
  :named kinding_Tm_arrow_99d3dc5e400f77bf5de78928eec28843))
; kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.List.Tot.Properties.fsti(434,15-434,20); use=FStar.List.Tot.Properties.fsti(434,15-434,20)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_8210668bd76a2fc50761a03cebe355d2.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u0 @x2))))
    :qid l_quant_interp_8210668bd76a2fc50761a03cebe355d2))
  :named l_quant_interp_8210668bd76a2fc50761a03cebe355d2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(437,7-437,41); use=FStar.List.Tot.Properties.fsti(437,7-437,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x1 @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(437,7-437,41); use=FStar.List.Tot.Properties.fsti(437,7-437,41)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.List.Tot.Properties.fsti(437,22-437,40); use=FStar.List.Tot.Properties.fsti(437,22-437,40)
        (or
         ;; def=FStar.List.Tot.Properties.fsti(437,22-437,29); use=FStar.List.Tot.Properties.fsti(437,22-437,29)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.List.Tot.Properties.fsti(437,33-437,40); use=FStar.List.Tot.Properties.fsti(437,33-437,40)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x3))))
       :qid l_quant_interp_8f34795af1608e6c0397e57f99cb0b3a.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x1 @u0 @x2))))
    :qid l_quant_interp_8f34795af1608e6c0397e57f99cb0b3a))
  :named l_quant_interp_8f34795af1608e6c0397e57f99cb0b3a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,7-436,56); use=FStar.List.Tot.Properties.fsti(436,7-436,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(436,7-436,56); use=FStar.List.Tot.Properties.fsti(436,7-436,56)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.List.Tot.Properties.fsti(436,25-436,32); use=FStar.List.Tot.Properties.fsti(436,25-436,32)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.List.Tot.Properties.fsti(436,36-436,43); use=FStar.List.Tot.Properties.fsti(436,36-436,43)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.List.Tot.Properties.fsti(436,48-436,55); use=FStar.List.Tot.Properties.fsti(436,48-436,55)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_cd3bbbc16445a7278b2cc1c85bb60881.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u0 @x2))))
    :qid l_quant_interp_cd3bbbc16445a7278b2cc1c85bb60881))
  :named l_quant_interp_cd3bbbc16445a7278b2cc1c85bb60881))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(435,7-435,55); use=FStar.List.Tot.Properties.fsti(435,7-435,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x1 @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(435,7-435,55); use=FStar.List.Tot.Properties.fsti(435,7-435,55)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         ;; def=FStar.List.Tot.Properties.fsti(435,22-435,29); use=FStar.List.Tot.Properties.fsti(435,22-435,29)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.List.Tot.Properties.fsti(435,33-435,40); use=FStar.List.Tot.Properties.fsti(435,33-435,40)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x3)))
        ;; def=FStar.List.Tot.Properties.fsti(435,46-435,54); use=FStar.List.Tot.Properties.fsti(435,46-435,54)
        (= @x3 @x4))
       :qid l_quant_interp_ce72c1c577e1af38f97c3994bbbc6675.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x1 @u0 @x2))))
    :qid l_quant_interp_ce72c1c577e1af38f97c3994bbbc6675))
  :named l_quant_interp_ce72c1c577e1af38f97c3994bbbc6675))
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
; Lemma: FStar.List.Tot.Properties.append_sorted
;;; Fact-ids: Name FStar.List.Tot.Properties.append_sorted; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))
      (HasType @x2 (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x0 @x1))
      (HasType @x3 (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x0 @x1))
      (HasType @x4 @x0)
      ;; def=FStar.List.Tot.Properties.fsti(445,36-445,52); use=FStar.List.Tot.Properties.fsti(445,36-445,52)
      (Valid
       ;; def=FStar.List.Tot.Properties.fsti(445,36-445,52); use=FStar.List.Tot.Properties.fsti(445,36-445,52)
       (FStar.List.Tot.Properties.total_order U_zero @x0 @x1))
      ;; def=FStar.List.Tot.Properties.fsti(446,39-446,78); use=FStar.List.Tot.Properties.fsti(446,39-446,78)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          ;; def=FStar.List.Tot.Properties.fsti(446,50-446,58); use=FStar.List.Tot.Properties.fsti(446,50-446,58)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x0 @x5 @x2)))
         (not (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x5))))
        :qid lemma_FStar.List.Tot.Properties.append_sorted.1))
      ;; def=FStar.List.Tot.Properties.fsti(447,39-447,73); use=FStar.List.Tot.Properties.fsti(447,39-447,73)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          ;; def=FStar.List.Tot.Properties.fsti(447,50-447,58); use=FStar.List.Tot.Properties.fsti(447,50-447,58)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x0 @x5 @x3)))
         ;; def=FStar.List.Tot.Properties.fsti(447,63-447,72); use=FStar.List.Tot.Properties.fsti(447,63-447,72)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x5)))
        :qid lemma_FStar.List.Tot.Properties.append_sorted.2)))
     ;; def=FStar.List.Tot.Properties.fsti(448,33-448,60); use=FStar.List.Tot.Properties.fsti(448,33-448,60)
     (BoxBool_proj_0
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token U_zero) ZFuel)
         @x0)
        @x1)
       (FStar.List.Tot.Base.op_At U_zero @x0 @x2 (Prims.Cons U_zero @x0 @x4 @x3)))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token U_zero) ZFuel)
         @x0)
        @x1)
       (FStar.List.Tot.Base.op_At U_zero @x0 @x2 (Prims.Cons U_zero @x0 @x4 @x3))))
    :qid lemma_FStar.List.Tot.Properties.append_sorted))
  :named lemma_FStar.List.Tot.Properties.append_sorted))
; Lemma: FStar.List.Tot.Properties.mem_memP
;;; Fact-ids: Name FStar.List.Tot.Properties.mem_memP; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (Prims.list U_zero @x0)))
     ;; def=FStar.List.Tot.Properties.fsti(38,17-38,40); use=FStar.List.Tot.Properties.fsti(38,17-38,40)
     (iff
      ;; def=FStar.List.Tot.Properties.fsti(38,18-38,25); use=FStar.List.Tot.Properties.fsti(38,18-38,25)
      (BoxBool_proj_0 (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x0 @x1 @x2))
      ;; def=FStar.List.Tot.Properties.fsti(38,31-38,39); use=FStar.List.Tot.Properties.fsti(38,31-38,39)
      (Valid
       ;; def=FStar.List.Tot.Properties.fsti(38,31-38,39); use=FStar.List.Tot.Properties.fsti(38,31-38,39)
       (FStar.List.Tot.Base.memP.fuel_instrumented ZFuel U_zero @x0 @x1 @x2))))
    :pattern
     ((FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x0 @x1 @x2)
      (FStar.List.Tot.Base.memP.fuel_instrumented ZFuel U_zero @x0 @x1 @x2))
    :qid lemma_FStar.List.Tot.Properties.mem_memP))
  :named lemma_FStar.List.Tot.Properties.mem_memP))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.append_sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(442,19-442,41); use=FStar.List.Tot.Properties.fsti(442,19-442,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Properties.fsti(442,29-442,40); use=FStar.List.Tot.Properties.fsti(442,29-442,40)
      (BoxBool_proj_0
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTF (FStar.List.Tot.Properties.sorted.fuel_instrumented_token U_zero) ZFuel)
          @x2)
         @x3)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_970b98d67fd2a0b3285034a53e768a79))
  :named refinement_interpretation_Tm_refine_970b98d67fd2a0b3285034a53e768a79))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.append_sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(442,19-442,41); use=FStar.List.Tot.Properties.fsti(442,19-442,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_970b98d67fd2a0b3285034a53e768a79 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_970b98d67fd2a0b3285034a53e768a79))
  :named refinement_kinding_Tm_refine_970b98d67fd2a0b3285034a53e768a79))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.op_At.1))
    :pattern ((FStar.List.Tot.Base.op_At@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.op_At))
  :named token_correspondence_FStar.List.Tot.Base.op_At))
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
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.spec_merge; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2))
      (HasType @x5 (Prims.list @u1 @x2))
      (HasType @x6 (Prims.list @u1 @x2)))
     (HasType
      (Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 U_zero @u1 Prims.bool (Prims.list @u1 @x2))))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_merge.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(433,5-433,16); use=FStar.List.Tot.Properties.fsti(433,5-433,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0)))
     (HasType (FStar.List.Tot.Properties.total_order @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.List.Tot.Properties.total_order @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Properties.total_order))
  :named typing_FStar.List.Tot.Properties.total_order))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.spec_merge; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18); use=Pulse.Lib.Sort.Merge.Spec.fst(6,8-6,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType @x4 (Prims.list @u0 @x1))
      (HasType @x5 (Prims.list @u0 @x1)))
     (HasType
      (Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.tuple2 U_zero @u0 Prims.bool (Prims.list @u0 @x1))))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_merge @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.Sort.Merge.Spec.spec_merge))
  :named typing_Pulse.Lib.Sort.Merge.Spec.spec_merge))
; typing_Tm_abs_4af9ce3a6746bff05bf08bc332a892f5
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(437,18-437,40); use=FStar.List.Tot.Properties.fsti(437,18-437,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_4af9ce3a6746bff05bf08bc332a892f5 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_4af9ce3a6746bff05bf08bc332a892f5 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_4af9ce3a6746bff05bf08bc332a892f5))
  :named typing_Tm_abs_4af9ce3a6746bff05bf08bc332a892f5))
; typing_Tm_abs_50d7720ebdf33252e1fb372e7c12759a
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
  :named typing_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
; typing_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,18-436,55); use=FStar.List.Tot.Properties.fsti(436,18-436,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x0 @u1 @x2))
    :qid typing_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
  :named typing_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
; typing_Tm_abs_9f468de1cd75ee5f1f0727648a483410
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(435,18-435,54); use=FStar.List.Tot.Properties.fsti(435,18-435,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_9f468de1cd75ee5f1f0727648a483410 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_9f468de1cd75ee5f1f0727648a483410 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_9f468de1cd75ee5f1f0727648a483410))
  :named typing_Tm_abs_9f468de1cd75ee5f1f0727648a483410))
; typing_Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(435,18-435,54); use=FStar.List.Tot.Properties.fsti(435,18-435,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0 @x0 @u1 @x2))
    :qid typing_Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0))
  :named typing_Tm_abs_ae65272b94b1f5b5a3e9ab1b98fe25e0))
; typing_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
  :named typing_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
; typing_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x0 @u1 @x2))
    :qid typing_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
  :named typing_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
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
; typing_Tm_abs_fb6bec97e0e9822aee2a2b4701c99034
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(437,18-437,40); use=FStar.List.Tot.Properties.fsti(437,18-437,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_fb6bec97e0e9822aee2a2b4701c99034 @x0 @u1 @x2))
    :qid typing_Tm_abs_fb6bec97e0e9822aee2a2b4701c99034))
  :named typing_Tm_abs_fb6bec97e0e9822aee2a2b4701c99034))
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
(declare-fun uu___5741 () Universe)
; t : Type (Type)
(declare-fun x_0c984b3176de06410487025dfa328601_1 () Term)
; binder_x_0c984b3176de06410487025dfa328601_1
;;; Fact-ids: 
(assert
 (! (HasType x_0c984b3176de06410487025dfa328601_1 (Tm_type uu___5741))
  :named binder_x_0c984b3176de06410487025dfa328601_1))
; order : _: t -> _: t -> Prims.bool (_: t -> _: t -> Prims.bool)
(declare-fun x_67baa748afcb1998e50321a3e6a31cb9_2 () Term)
; _: t -> _: t -> bool
(declare-fun Tm_arrow_7894ded1c759bd34fa798c98fa0da975 (Universe) Term)
; kinding_Tm_arrow_7894ded1c759bd34fa798c98fa0da975
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-82,24); use=Pulse.Lib.Sort.Merge.Spec.fst(82,10-82,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_7894ded1c759bd34fa798c98fa0da975))
  :named kinding_Tm_arrow_7894ded1c759bd34fa798c98fa0da975))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-82,24); use=Pulse.Lib.Sort.Merge.Spec.fst(82,10-82,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_7894ded1c759bd34fa798c98fa0da975))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_7894ded1c759bd34fa798c98fa0da975))
; interpretation_Tm_arrow_7894ded1c759bd34fa798c98fa0da975
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-82,24); use=Pulse.Lib.Sort.Merge.Spec.fst(82,10-82,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-82,24); use=Pulse.Lib.Sort.Merge.Spec.fst(82,10-82,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_0c984b3176de06410487025dfa328601_1)
          (HasType @x3 x_0c984b3176de06410487025dfa328601_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7894ded1c759bd34fa798c98fa0da975.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-82,24); use=Pulse.Lib.Sort.Merge.Spec.fst(82,10-82,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_0c984b3176de06410487025dfa328601_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7894ded1c759bd34fa798c98fa0da975.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7894ded1c759bd34fa798c98fa0da975))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_7894ded1c759bd34fa798c98fa0da975))
; binder_x_67baa748afcb1998e50321a3e6a31cb9_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_67baa748afcb1998e50321a3e6a31cb9_2
   (Tm_arrow_7894ded1c759bd34fa798c98fa0da975 uu___5741))
  :named binder_x_67baa748afcb1998e50321a3e6a31cb9_2))
; compare : _: t -> _: t -> Prims.int (_: t -> _: t -> Prims.int)
(declare-fun x_3266cda86fc907751df5325d6f31ab01_3 () Term)
; _: t -> _: t -> int
(declare-fun Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac (Universe) Term)
; kinding_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-83,25); use=Pulse.Lib.Sort.Merge.Spec.fst(83,12-83,25)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac))
  :named kinding_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-83,25); use=Pulse.Lib.Sort.Merge.Spec.fst(83,12-83,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac))
; interpretation_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-83,25); use=Pulse.Lib.Sort.Merge.Spec.fst(83,12-83,25)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-83,25); use=Pulse.Lib.Sort.Merge.Spec.fst(83,12-83,25)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_0c984b3176de06410487025dfa328601_1)
          (HasType @x3 x_0c984b3176de06410487025dfa328601_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(81,4-83,25); use=Pulse.Lib.Sort.Merge.Spec.fst(83,12-83,25)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_0c984b3176de06410487025dfa328601_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac))
; binder_x_3266cda86fc907751df5325d6f31ab01_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3266cda86fc907751df5325d6f31ab01_3
   (Tm_arrow_fe83a97a01d9b5e3b117b2d27029c1ac uu___5741))
  :named binder_x_3266cda86fc907751df5325d6f31ab01_3))
; accu : Prims.list t (Prims.list t)
(declare-fun x_4e3f82035e4cac414cb374064ec07560_4 () Term)
; binder_x_4e3f82035e4cac414cb374064ec07560_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_4e3f82035e4cac414cb374064ec07560_4
   (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
  :named binder_x_4e3f82035e4cac414cb374064ec07560_4))
; l1 : Prims.list t (Prims.list t)
(declare-fun x_4e3f82035e4cac414cb374064ec07560_5 () Term)
; binder_x_4e3f82035e4cac414cb374064ec07560_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_4e3f82035e4cac414cb374064ec07560_5
   (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
  :named binder_x_4e3f82035e4cac414cb374064ec07560_5))
; l2 : Prims.list t (Prims.list t)
(declare-fun x_4e3f82035e4cac414cb374064ec07560_6 () Term)
; binder_x_4e3f82035e4cac414cb374064ec07560_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_4e3f82035e4cac414cb374064ec07560_6
   (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
  :named binder_x_4e3f82035e4cac414cb374064ec07560_6))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Lib.Sort.Merge.Spec.spec_merge_correct
 (Universe Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.spec_merge_correct@tok (Universe) Term)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Properties.sorted @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.List.Tot.Properties.sorted@tok @u0) @x1) @x2))
    :pattern ((FStar.List.Tot.Properties.sorted @u0 @x1 @x2))
    :qid @kick_partial_app_b9f8d40f104a0b6e8b4e05653c86a757))
  :named @kick_partial_app_b9f8d40f104a0b6e8b4e05653c86a757))


























; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (x: t) (y: t) (z: t). order x y /\ order y z ==> order x z) /\
;   (forall (x: t) (y: t). order x y == (compare x y < 0)) /\
;   (forall (x: t) (y: t). compare x y < 0 <==> compare y x > 0) /\
;   FStar.List.Tot.Properties.sorted order (accu @ l1) /\
;   FStar.List.Tot.Properties.sorted order (accu @ l2) /\
;   (forall (pure_result: Prims.unit).
;       (let sorted, res = Pulse.Lib.Sort.Merge.Spec.spec_merge compare accu l1 l2 in
;         FStar.List.Tot.Base.length res ==
;         FStar.List.Tot.Base.length accu + FStar.List.Tot.Base.length l1 +
;         FStar.List.Tot.Base.length l2 /\
;         (forall (x: t).
;             FStar.List.Tot.Base.memP x res <==> FStar.List.Tot.Base.memP x (accu @ l1 @ l2)) /\
;         (match sorted with
;           | true -> FStar.List.Tot.Properties.sorted order res
;           | _ ->
;             exists (x1: t) (x2: t).
;               FStar.List.Tot.Base.memP x1 l1 /\ FStar.List.Tot.Base.memP x2 l2 /\ compare x1 x2 == 0
;         )) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? (l1, l2)._1) /\ ~(Nil? (l1, l2)._2) /\ ~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;         Prims.l_False) /\
;       (forall (b: Prims.list t).
;           (l1, l2) == ([], b) ==>
;           (forall (pure_result: Prims.unit).
;               FStar.List.Tot.Base.length (accu @ l2) =
;               FStar.List.Tot.Base.length accu + FStar.List.Tot.Base.length l2 ==>
;               k pure_result)) /\
;       (~(Nil? (l1, l2)._1) ==>
;         (forall (b: Prims.list t).
;             (l1, l2) == (b, []) ==>
;             (forall (pure_result: Prims.unit).
;                 l1 @ [] == l1 ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.List.Tot.Base.length (accu @ l1) =
;                     FStar.List.Tot.Base.length accu + FStar.List.Tot.Base.length l1 ==>
;                     k pure_result))) /\
;         (~(Nil? (l1, l2)._2) ==>
;           (forall (b: t) (b: Prims.list t) (b: t) (b: Prims.list t).
;               (l1, l2) == (b :: b, b :: b) ==>
;               (forall (b: Prims.int).
;                   compare b b == b ==>
;                   (forall (k: Prims.pure_post Prims.unit).
;                       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                       (b = 0 == true ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.List.Tot.Base.length (l1 @ l2) =
;                             FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 ==>
;                             (forall (pure_result: Prims.unit).
;                                 FStar.List.Tot.Base.length (accu @ l1 @ l2) =
;                                 FStar.List.Tot.Base.length accu +
;                                 FStar.List.Tot.Base.length (l1 @ l2) ==>
;                                 k pure_result))) /\
;                       (~(b = 0 = true) ==>
;                         (forall (b: Prims.bool).
;                             b = 0 == b ==>
;                             (forall (k: Prims.pure_post Prims.unit).
;                                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)}
;                                     k x ==> k x) ==>
;                                 (b < 0 == true ==>
;                                   (forall (b: Prims.list t).
;                                       accu @ [b] == b ==>
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.List.Tot.Base.length (accu @ [b]) =
;                                           FStar.List.Tot.Base.length accu +
;                                           FStar.List.Tot.Base.length [b] ==>
;                                           (forall (pure_result: Prims.unit).
;                                               accu @ l1 @ l2 == (accu @ l1) @ l2 ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   accu @ [b] @ b == (accu @ [b]) @ b ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       b @ b @ l2 == (b @ b) @ l2 ==>
;                                                       (forall (pure_result: Prims.unit).
;                                                           accu @ [b] @ l2 == (accu @ [b]) @ l2 ==>
;                                                           FStar.List.Tot.Properties.sorted order
;                                                             (b @ b) /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.List.Tot.Properties.sorted order
;                                                                 b /\
;                                                               FStar.List.Tot.Properties.sorted order
;                                                                 b ==>
;                                                               FStar.List.Tot.Properties.sorted order
;                                                                 (accu @ l2) /\
;                                                               (forall (pure_result: Prims.unit).
;                                                                   FStar.List.Tot.Properties.sorted order
;                                                                     accu /\
;                                                                   FStar.List.Tot.Properties.sorted order
;                                                                     l2 ==>
;                                                                   FStar.List.Tot.Properties.sorted order
;                                                                     (accu @ [b]) /\
;                                                                   FStar.List.Tot.Properties.sorted order
;                                                                     ([b] @ l2) /\ Cons? [b] /\
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       FStar.List.Tot.Properties.sorted
;                                                                         order
;                                                                         (accu @ [b] @ l2) ==>
;                                                                       FStar.List.Tot.Base.length b +
;                                                                       FStar.List.Tot.Base.length l2 <<
;                                                                       FStar.List.Tot.Base.length l1 +
;                                                                       FStar.List.Tot.Base.length l2 /\
;                                                                       (forall (any_result:
;                                                                           Prims.list t).
;                                                                           l2 == any_result ==>
;                                                                           (forall (x: t)
;                                                                               (y: t)
;                                                                               (z: t).
;                                                                               order x y /\ order y z ==>
;                                                                               order x z) /\
;                                                                           (forall (x: t) (y: t).
;                                                                               order x y ==
;                                                                               (compare x y < 0)) /\
;                                                                           (forall (x: t) (y: t).
;                                                                               compare x y < 0 <==>
;                                                                               compare y x > 0) /\
;                                                                           FStar.List.Tot.Properties.sorted
;                                                                             order
;                                                                             (b @ b) /\
;                                                                           FStar.List.Tot.Properties.sorted
;                                                                             order
;                                                                             (b @ l2) /\
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               (let sorted, res =
;                                                                                   Pulse.Lib.Sort.Merge.Spec.spec_merge
;                                                                                     compare
;                                                                                     b
;                                                                                     b
;                                                                                     l2
;                                                                                 in
;                                                                                 FStar.List.Tot.Base.length
;                                                                                   res ==
;                                                                                 FStar.List.Tot.Base.length
;                                                                                   b +
;                                                                                 FStar.List.Tot.Base.length
;                                                                                   b +
;                                                                                 FStar.List.Tot.Base.length
;                                                                                   l2 /\
;                                                                                 (forall (x: t).
;                                                                                     FStar.List.Tot.Base.memP
;                                                                                       x
;                                                                                       res <==>
;                                                                                     FStar.List.Tot.Base.memP
;                                                                                       x
;                                                                                       (b @ b @ l2)) /\
;                                                                                 (match sorted with
;                                                                                   | true ->
;                                                                                     FStar.List.Tot.Properties.sorted
;                                                                                       order
;                                                                                       res
;                                                                                   | _ ->
;                                                                                     exists (x1: t)
;                                                                                       (x2: t).
;                                                                                       FStar.List.Tot.Base.memP
;                                                                                         x1
;                                                                                         b /\
;                                                                                       FStar.List.Tot.Base.memP
;                                                                                         x2
;                                                                                         l2 /\
;                                                                                       compare x1 x2 ==
;                                                                                       0)) ==>
;                                                                               k pure_result)))))))))
;                                       ))) /\
;                                 (~(b < 0 = true) ==>
;                                   (forall (b: Prims.bool).
;                                       b < 0 == b ==>
;                                       (forall (b: Prims.list t).
;                                           accu @ [b] == b ==>
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.List.Tot.Base.length (accu @ [b]) =
;                                               FStar.List.Tot.Base.length accu +
;                                               FStar.List.Tot.Base.length [b] ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   (forall (a: t).
;                                                       FStar.List.Tot.Base.memP a (l1 @ l2) <==>
;                                                       FStar.List.Tot.Base.memP a l1 \/
;                                                       FStar.List.Tot.Base.memP a l2) ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       (forall (a: t).
;                                                           FStar.List.Tot.Base.memP a
;                                                             (accu @ l1 @ l2) <==>
;                                                           FStar.List.Tot.Base.memP a accu \/
;                                                           FStar.List.Tot.Base.memP a (l1 @ l2)) ==>
;                                                       (forall (pure_result: Prims.unit).
;                                                           (forall (a: t).
;                                                               FStar.List.Tot.Base.memP a
;                                                                 (accu @ [b]) <==>
;                                                               FStar.List.Tot.Base.memP a accu \/
;                                                               FStar.List.Tot.Base.memP a [b]) ==>
;                                                           (forall (pure_result: Prims.unit).
;                                                               (forall (a: t).
;                                                                   FStar.List.Tot.Base.memP a
;                                                                     (l1 @ b) <==>
;                                                                   FStar.List.Tot.Base.memP a l1 \/
;                                                                   FStar.List.Tot.Base.memP a b) ==>
;                                                               (forall (pure_result: Prims.unit).
;                                                                   (forall (a: t).
;                                                                       FStar.List.Tot.Base.memP a
;                                                                         (b @ l1 @ b) <==>
;                                                                       FStar.List.Tot.Base.memP a b \/
;                                                                       FStar.List.Tot.Base.memP a
;                                                                         (l1 @ b)) ==>
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       accu @ [b] @ b ==
;                                                                       (accu @ [b]) @ b ==>
;                                                                       FStar.List.Tot.Properties.sorted
;                                                                         order
;                                                                         (b @ b) /\
;                                                                       (forall (pure_result:
;                                                                           Prims.unit).
;                                                                           FStar.List.Tot.Properties.sorted
;                                                                             order
;                                                                             b /\
;                                                                           FStar.List.Tot.Properties.sorted
;                                                                             order
;                                                                             b ==>
;                                                                           FStar.List.Tot.Properties.sorted
;                                                                             order
;                                                                             (accu @ l1) /\
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               FStar.List.Tot.Properties.sorted
;                                                                                 order
;                                                                                 accu /\
;                                                                               FStar.List.Tot.Properties.sorted
;                                                                                 order
;                                                                                 l1 ==>
;                                                                               FStar.List.Tot.Properties.sorted
;                                                                                 order
;                                                                                 (accu @ [b]) /\
;                                                                               FStar.List.Tot.Properties.sorted
;                                                                                 order
;                                                                                 ([b] @ l1) /\
;                                                                               Cons? [b] /\
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   FStar.List.Tot.Properties.sorted
;                                                                                     order
;                                                                                     (accu @ [b] @ l1
;                                                                                     ) ==>
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       accu @
;                                                                                       [b] @ l1 ==
;                                                                                       (accu @ [b]) @
;                                                                                       l1 ==>
;                                                                                       FStar.List.Tot.Base.length
;                                                                                         l1 +
;                                                                                       FStar.List.Tot.Base.length
;                                                                                         b <<
;                                                                                       FStar.List.Tot.Base.length
;                                                                                         l1 +
;                                                                                       FStar.List.Tot.Base.length
;                                                                                         l2 /\
;                                                                                       (forall (any_result:
;                                                                                           Prims.list
;                                                                                             t).
;                                                                                           b ==
;                                                                                           any_result ==>
;                                                                                           (forall (x:
;                                                                                               t)
;                                                                                               (y: t)
;                                                                                               (z: t)
;                                                                                             .
;                                                                                               order x
;                                                                                                 y /\
;                                                                                               order y
;                                                                                                 z ==>
;                                                                                               order x
;                                                                                                 z) /\
;                                                                                           (forall (x:
;                                                                                               t)
;                                                                                               (y: t)
;                                                                                             .
;                                                                                               order x
;                                                                                                 y ==
;                                                                                               (compare
;                                                                                                 x
;                                                                                                 y <
;                                                                                               0)) /\
;                                                                                           (forall (x:
;                                                                                               t)
;                                                                                               (y: t)
;                                                                                             .
;                                                                                               compare
;                                                                                                 x
;                                                                                                 y <
;                                                                                               0 <==>
;                                                                                               compare
;                                                                                                 y
;                                                                                                 x >
;                                                                                               0) /\
;                                                                                           FStar.List.Tot.Properties.sorted
;                                                                                             order
;                                                                                             (b @ l1) /\
;                                                                                           FStar.List.Tot.Properties.sorted
;                                                                                             order
;                                                                                             (b @ b) /\
;                                                                                           (forall (pure_result:
;                                                                                               Prims.unit)
;                                                                                             .
;                                                                                               (let
;                                                                                                 sorted,
;                                                                                                 res
;                                                                                                 =
;                                                                                                   Pulse.Lib.Sort.Merge.Spec.spec_merge
;                                                                                                     compare
;                                                                                                     b
;                                                                                                     l1
;                                                                                                     b
; 
;                                                                                                 in
;                                                                                                 FStar.List.Tot.Base.length
;                                                                                                   res
;                                                                                                  ==
;                                                                                                 FStar.List.Tot.Base.length
;                                                                                                   b +
;                                                                                                 FStar.List.Tot.Base.length
;                                                                                                   l1 +
;                                                                                                 FStar.List.Tot.Base.length
;                                                                                                   b /\
;                                                                                                 (forall
;                                                                                                     (x:
;                                                                                                     t)
;                                                                                                   .
;                                                                                                     FStar.List.Tot.Base.memP
;                                                                                                       x
;                                                                                                       res
;                                                                                                      <==>
;                                                                                                     FStar.List.Tot.Base.memP
;                                                                                                       x
;                                                                                                       (
;                                                                                                         b @
;                                                                                                         l1 @
;                                                                                                         b
;                                                                                                       )
; 
;                                                                                                 ) /\
;                                                                                                 (match
;                                                                                                     sorted
;                                                                                                   with
;                                                                                                   | true ->
;                                                                                                     FStar.List.Tot.Properties.sorted
;                                                                                                       order
;                                                                                                       res
; 
;                                                                                                   | _ ->
;                                                                                                     exists
;                                                                                                       (x1:
;                                                                                                       t)
;                                                                                                       (x2:
;                                                                                                       t)
;                                                                                                     .
;                                                                                                       FStar.List.Tot.Base.memP
;                                                                                                         x1
;                                                                                                         l1
;                                                                                                        /\
;                                                                                                       FStar.List.Tot.Base.memP
;                                                                                                         x2
;                                                                                                         b
;                                                                                                        /\
;                                                                                                       compare
;                                                                                                         x1
;                                                                                                         x2
;                                                                                                        ==
;                                                                                                       0
;                                                                                                 )) ==>
;                                                                                               k pure_result
;                                                                                               ))))))
;                                                                   )))))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec spec_merge_correct’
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
   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,4-89,59); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
       (forall ((@x1 Term) (@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x1 x_0c984b3176de06410487025dfa328601_1)
           (HasType @x2 x_0c984b3176de06410487025dfa328601_1)
           (HasType @x3 x_0c984b3176de06410487025dfa328601_1)
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,21-89,30); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (BoxBool_proj_0 (ApplyTT (ApplyTT x_67baa748afcb1998e50321a3e6a31cb9_2 @x1) @x2))
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,34-89,43); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (BoxBool_proj_0 (ApplyTT (ApplyTT x_67baa748afcb1998e50321a3e6a31cb9_2 @x2) @x3)))
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,49-89,58); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
          (BoxBool_proj_0 (ApplyTT (ApplyTT x_67baa748afcb1998e50321a3e6a31cb9_2 @x1) @x3)))
         :qid @query.1))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,4-90,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 x_0c984b3176de06410487025dfa328601_1)
           (HasType @x2 x_0c984b3176de06410487025dfa328601_1))
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,18-90,48); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
          (=
           (ApplyTT (ApplyTT x_67baa748afcb1998e50321a3e6a31cb9_2 @x1) @x2)
           (Prims.op_LessThan
            (ApplyTT (ApplyTT x_3266cda86fc907751df5325d6f31ab01_3 @x1) @x2)
            (BoxInt 0))))
         :qid @query.2))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,4-91,57); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 x_0c984b3176de06410487025dfa328601_1)
           (HasType @x2 x_0c984b3176de06410487025dfa328601_1))
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,18-91,56); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
          (iff
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,19-91,34); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (<
            (BoxInt_proj_0 (ApplyTT (ApplyTT x_3266cda86fc907751df5325d6f31ab01_3 @x1) @x2))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,40-91,55); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (>
            (BoxInt_proj_0 (ApplyTT (ApplyTT x_3266cda86fc907751df5325d6f31ab01_3 @x2) @x1))
            (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.3))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(92,4-92,53); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.List.Tot.Properties.sorted@tok uu___5741)
           x_0c984b3176de06410487025dfa328601_1)
          x_67baa748afcb1998e50321a3e6a31cb9_2)
         (FStar.List.Tot.Base.append
          uu___5741
          x_0c984b3176de06410487025dfa328601_1
          x_4e3f82035e4cac414cb374064ec07560_4
          x_4e3f82035e4cac414cb374064ec07560_5)))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(93,4-93,53); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.List.Tot.Properties.sorted@tok uu___5741)
           x_0c984b3176de06410487025dfa328601_1)
          x_67baa748afcb1998e50321a3e6a31cb9_2)
         (FStar.List.Tot.Base.append
          uu___5741
          x_0c984b3176de06410487025dfa328601_1
          x_4e3f82035e4cac414cb374064ec07560_4
          x_4e3f82035e4cac414cb374064ec07560_6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           (let
             ((@lb2
               (Pulse.Lib.Sort.Merge.Spec.spec_merge
                uu___5741
                x_0c984b3176de06410487025dfa328601_1
                x_3266cda86fc907751df5325d6f31ab01_3
                x_4e3f82035e4cac414cb374064ec07560_4
                x_4e3f82035e4cac414cb374064ec07560_5
                x_4e3f82035e4cac414cb374064ec07560_6)))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-102,5); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
            (and
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-97,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
             (or
              label_2
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-97,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
              (=
               (FStar.List.Tot.Base.length
                uu___5741
                x_0c984b3176de06410487025dfa328601_1
                (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))
               (Prims.op_Addition
                (Prims.op_Addition
                 (FStar.List.Tot.Base.length
                  uu___5741
                  x_0c984b3176de06410487025dfa328601_1
                  x_4e3f82035e4cac414cb374064ec07560_4)
                 (FStar.List.Tot.Base.length
                  uu___5741
                  x_0c984b3176de06410487025dfa328601_1
                  x_4e3f82035e4cac414cb374064ec07560_5))
                (FStar.List.Tot.Base.length
                 uu___5741
                 x_0c984b3176de06410487025dfa328601_1
                 x_4e3f82035e4cac414cb374064ec07560_6))))
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,4-98,108); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_0c984b3176de06410487025dfa328601_1)
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                (or
                 label_3
                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                 (iff
                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,35); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                  (Valid
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,35); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                   (FStar.List.Tot.Base.memP
                    uu___5741
                    x_0c984b3176de06410487025dfa328601_1
                    @x3
                    (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,41-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                  (Valid
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,41-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                   (FStar.List.Tot.Base.memP
                    uu___5741
                    x_0c984b3176de06410487025dfa328601_1
                    @x3
                    (FStar.List.Tot.Base.append
                     uu___5741
                     x_0c984b3176de06410487025dfa328601_1
                     x_4e3f82035e4cac414cb374064ec07560_4
                     (FStar.List.Tot.Base.append
                      uu___5741
                      x_0c984b3176de06410487025dfa328601_1
                      x_4e3f82035e4cac414cb374064ec07560_5
                      x_4e3f82035e4cac414cb374064ec07560_6)))))))
               :qid @query.5))
             (let ((@lb3 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2)))
              (ite
               (= @lb3 (BoxBool true))
               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(100,9-100,34); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
               (or
                label_4
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(100,9-100,34); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                (BoxBool_proj_0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.List.Tot.Properties.sorted@tok uu___5741)
                    x_0c984b3176de06410487025dfa328601_1)
                   x_67baa748afcb1998e50321a3e6a31cb9_2)
                  (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))))
               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,9-101,90); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
               (or
                label_5
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,9-101,90); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                (exists ((@x4 Term) (@x5 Term))
                 (! (and
                   (HasType @x4 x_0c984b3176de06410487025dfa328601_1)
                   (HasType @x5 x_0c984b3176de06410487025dfa328601_1)
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,25-101,44); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                   (Valid
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,25-101,44); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                    (FStar.List.Tot.Base.memP
                     uu___5741
                     x_0c984b3176de06410487025dfa328601_1
                     @x4
                     x_4e3f82035e4cac414cb374064ec07560_5))
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,48-101,67); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                   (Valid
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,48-101,67); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                    (FStar.List.Tot.Base.memP
                     uu___5741
                     x_0c984b3176de06410487025dfa328601_1
                     @x5
                     x_4e3f82035e4cac414cb374064ec07560_6))
                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,71-101,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                   (= (ApplyTT (ApplyTT x_3266cda86fc907751df5325d6f31ab01_3 @x4) @x5) (BoxInt 0)))
                  :qid @query.6))))))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
            (ApplyTT @x0 @x1)))
         :qid @query.4)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.8)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
         (and
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(106,4-108,24); use=Pulse.Lib.Sort.Merge.Spec.fst(106,4-108,24)
           (and
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(106,4-106,9); use=Pulse.Lib.Sort.Merge.Spec.fst(106,4-106,9)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(106,4-106,9); use=Pulse.Lib.Sort.Merge.Spec.fst(106,4-106,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___5741
               x_0c984b3176de06410487025dfa328601_1
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___5741
                uu___5741
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (FStar.Pervasives.Native.Mktuple2
                 uu___5741
                 uu___5741
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 x_4e3f82035e4cac414cb374064ec07560_5
                 x_4e3f82035e4cac414cb374064ec07560_6)))))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(107,4-107,9); use=Pulse.Lib.Sort.Merge.Spec.fst(107,4-107,9)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(107,4-107,9); use=Pulse.Lib.Sort.Merge.Spec.fst(107,4-107,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___5741
               x_0c984b3176de06410487025dfa328601_1
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___5741
                uu___5741
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (FStar.Pervasives.Native.Mktuple2
                 uu___5741
                 uu___5741
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 x_4e3f82035e4cac414cb374064ec07560_5
                 x_4e3f82035e4cac414cb374064ec07560_6)))))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(108,4-108,24); use=Pulse.Lib.Sort.Merge.Spec.fst(108,4-108,24)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(108,4-108,24); use=Pulse.Lib.Sort.Merge.Spec.fst(108,4-108,24)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___5741
                x_0c984b3176de06410487025dfa328601_1
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 uu___5741
                 uu___5741
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___5741
                  uu___5741
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  x_4e3f82035e4cac414cb374064ec07560_5
                  x_4e3f82035e4cac414cb374064ec07560_6))))
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___5741
                x_0c984b3176de06410487025dfa328601_1
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___5741
                 uu___5741
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___5741
                  uu___5741
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  x_4e3f82035e4cac414cb374064ec07560_5
                  x_4e3f82035e4cac414cb374064ec07560_6)))))))
           label_6)
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,8-106,9); use=Pulse.Lib.Sort.Merge.Spec.fst(105,8-106,9)
              (=
               (FStar.Pervasives.Native.Mktuple2
                uu___5741
                uu___5741
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                x_4e3f82035e4cac414cb374064ec07560_5
                x_4e3f82035e4cac414cb374064ec07560_6)
               (FStar.Pervasives.Native.Mktuple2
                uu___5741
                uu___5741
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (Prims.Nil uu___5741 x_0c984b3176de06410487025dfa328601_1)
                @x2)))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(106,22-106,35)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.unit)
                 ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=Pulse.Lib.Sort.Merge.Spec.fst(106,22-106,35)
                 (=
                  (FStar.List.Tot.Base.length
                   uu___5741
                   x_0c984b3176de06410487025dfa328601_1
                   (FStar.List.Tot.Base.op_At
                    uu___5741
                    x_0c984b3176de06410487025dfa328601_1
                    x_4e3f82035e4cac414cb374064ec07560_4
                    x_4e3f82035e4cac414cb374064ec07560_6))
                  (Prims.op_Addition
                   (FStar.List.Tot.Base.length
                    uu___5741
                    x_0c984b3176de06410487025dfa328601_1
                    x_4e3f82035e4cac414cb374064ec07560_4)
                   (FStar.List.Tot.Base.length
                    uu___5741
                    x_0c984b3176de06410487025dfa328601_1
                    x_4e3f82035e4cac414cb374064ec07560_6))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(106,22-106,35)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(106,22-106,35)
                 (ApplyTT @x1 @x3)))
               :qid @query.10)))
            :qid @query.9))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (not
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(106,4-106,9); use=Pulse.Lib.Sort.Merge.Spec.fst(106,4-106,9)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___5741
              x_0c984b3176de06410487025dfa328601_1
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               uu___5741
               uu___5741
               (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
               (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
               (FStar.Pervasives.Native.Mktuple2
                uu___5741
                uu___5741
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                x_4e3f82035e4cac414cb374064ec07560_5
                x_4e3f82035e4cac414cb374064ec07560_6)))))
           ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
           (and
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,8-107,9); use=Pulse.Lib.Sort.Merge.Spec.fst(105,8-107,9)
                (=
                 (FStar.Pervasives.Native.Mktuple2
                  uu___5741
                  uu___5741
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  x_4e3f82035e4cac414cb374064ec07560_5
                  x_4e3f82035e4cac414cb374064ec07560_6)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___5741
                  uu___5741
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  @x2
                  (Prims.Nil uu___5741 x_0c984b3176de06410487025dfa328601_1))))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(107,22-107,34)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.unit)
                   ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=Pulse.Lib.Sort.Merge.Spec.fst(107,22-107,34)
                   (=
                    (FStar.List.Tot.Base.op_At
                     uu___5741
                     x_0c984b3176de06410487025dfa328601_1
                     x_4e3f82035e4cac414cb374064ec07560_5
                     (Prims.Nil uu___5741 x_0c984b3176de06410487025dfa328601_1))
                    x_4e3f82035e4cac414cb374064ec07560_5))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(107,48-107,61)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.unit)
                      ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=Pulse.Lib.Sort.Merge.Spec.fst(107,48-107,61)
                      (=
                       (FStar.List.Tot.Base.length
                        uu___5741
                        x_0c984b3176de06410487025dfa328601_1
                        (FStar.List.Tot.Base.op_At
                         uu___5741
                         x_0c984b3176de06410487025dfa328601_1
                         x_4e3f82035e4cac414cb374064ec07560_4
                         x_4e3f82035e4cac414cb374064ec07560_5))
                       (Prims.op_Addition
                        (FStar.List.Tot.Base.length
                         uu___5741
                         x_0c984b3176de06410487025dfa328601_1
                         x_4e3f82035e4cac414cb374064ec07560_4)
                        (FStar.List.Tot.Base.length
                         uu___5741
                         x_0c984b3176de06410487025dfa328601_1
                         x_4e3f82035e4cac414cb374064ec07560_5))))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(107,48-107,61)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(107,48-107,61)
                      (ApplyTT @x1 @x4)))
                    :qid @query.13)))
                 :qid @query.12)))
              :qid @query.11))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
             (not
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(107,4-107,9); use=Pulse.Lib.Sort.Merge.Spec.fst(107,4-107,9)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___5741
                x_0c984b3176de06410487025dfa328601_1
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___5741
                 uu___5741
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___5741
                  uu___5741
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                  x_4e3f82035e4cac414cb374064ec07560_5
                  x_4e3f82035e4cac414cb374064ec07560_6)))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 x_0c984b3176de06410487025dfa328601_1)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 x_0c984b3176de06410487025dfa328601_1)
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1))
                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,8-108,24); use=Pulse.Lib.Sort.Merge.Spec.fst(105,8-108,24)
                          (=
                           (FStar.Pervasives.Native.Mktuple2
                            uu___5741
                            uu___5741
                            (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                            (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                            x_4e3f82035e4cac414cb374064ec07560_5
                            x_4e3f82035e4cac414cb374064ec07560_6)
                           (FStar.Pervasives.Native.Mktuple2
                            uu___5741
                            uu___5741
                            (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                            (Prims.list uu___5741 x_0c984b3176de06410487025dfa328601_1)
                            (Prims.Cons uu___5741 x_0c984b3176de06410487025dfa328601_1 @x2 @x3)
                            (Prims.Cons uu___5741 x_0c984b3176de06410487025dfa328601_1 @x4 @x5))))
                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.int)
                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(109,8-109,25); use=Pulse.Lib.Sort.Merge.Spec.fst(109,8-109,25)
                             (= (ApplyTT (ApplyTT x_3266cda86fc907751df5325d6f31ab01_3 @x2) @x4) @x6))
                            ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                                ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                (forall ((@x8 Term))
                                 (! (implies
                                   ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                   (Valid
                                    ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                    (ApplyTT @x1 @x8))
                                   ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                   (Valid
                                    ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                    (ApplyTT @x7 @x8)))
                                  :weight 0
                                  :pattern ((ApplyTT @x7 @x8))
                                  :qid @query.20)))
                               ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                               (and
                                (implies
                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(110,7-110,12); use=Pulse.Lib.Sort.Merge.Spec.fst(110,7-110,12)
                                 (= (Prims.op_Equality Prims.int @x6 (BoxInt 0)) (BoxBool true))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(112,15-112,28)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=Pulse.Lib.Sort.Merge.Spec.fst(112,15-112,28)
                                     (=
                                      (FStar.List.Tot.Base.length
                                       uu___5741
                                       x_0c984b3176de06410487025dfa328601_1
                                       (FStar.List.Tot.Base.op_At
                                        uu___5741
                                        x_0c984b3176de06410487025dfa328601_1
                                        x_4e3f82035e4cac414cb374064ec07560_5
                                        x_4e3f82035e4cac414cb374064ec07560_6))
                                      (Prims.op_Addition
                                       (FStar.List.Tot.Base.length
                                        uu___5741
                                        x_0c984b3176de06410487025dfa328601_1
                                        x_4e3f82035e4cac414cb374064ec07560_5)
                                       (FStar.List.Tot.Base.length
                                        uu___5741
                                        x_0c984b3176de06410487025dfa328601_1
                                        x_4e3f82035e4cac414cb374064ec07560_6))))
                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(113,15-113,28)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.unit)
                                        ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=Pulse.Lib.Sort.Merge.Spec.fst(113,15-113,28)
                                        (=
                                         (FStar.List.Tot.Base.length
                                          uu___5741
                                          x_0c984b3176de06410487025dfa328601_1
                                          (FStar.List.Tot.Base.op_At
                                           uu___5741
                                           x_0c984b3176de06410487025dfa328601_1
                                           x_4e3f82035e4cac414cb374064ec07560_4
                                           (FStar.List.Tot.Base.append
                                            uu___5741
                                            x_0c984b3176de06410487025dfa328601_1
                                            x_4e3f82035e4cac414cb374064ec07560_5
                                            x_4e3f82035e4cac414cb374064ec07560_6)))
                                         (Prims.op_Addition
                                          (FStar.List.Tot.Base.length
                                           uu___5741
                                           x_0c984b3176de06410487025dfa328601_1
                                           x_4e3f82035e4cac414cb374064ec07560_4)
                                          (FStar.List.Tot.Base.length
                                           uu___5741
                                           x_0c984b3176de06410487025dfa328601_1
                                           (FStar.List.Tot.Base.append
                                            uu___5741
                                            x_0c984b3176de06410487025dfa328601_1
                                            x_4e3f82035e4cac414cb374064ec07560_5
                                            x_4e3f82035e4cac414cb374064ec07560_6)))))
                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(113,15-113,28)
                                       (Valid
                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(113,15-113,28)
                                        (ApplyTT @x7 @x9)))
                                      :qid @query.22)))
                                   :qid @query.21)))
                                (implies
                                 ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                 (not
                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(110,7-110,12); use=Pulse.Lib.Sort.Merge.Spec.fst(110,7-110,12)
                                  (= (Prims.op_Equality Prims.int @x6 (BoxInt 0)) (BoxBool true)))
                                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.bool)
                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(110,7-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(110,7-142,7)
                                     (= (Prims.op_Equality Prims.int @x6 (BoxInt 0)) @x8))
                                    ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 (Prims.pure_post U_zero Prims.unit))
                                        ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                           (Valid
                                            ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                            (ApplyTT @x7 @x10))
                                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                           (Valid
                                            ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                            (ApplyTT @x9 @x10)))
                                          :weight 0
                                          :pattern ((ApplyTT @x9 @x10))
                                          :qid @query.25)))
                                       ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                       (and
                                        (implies
                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(115,12-115,17); use=Pulse.Lib.Sort.Merge.Spec.fst(115,12-115,17)
                                         (= (Prims.op_LessThan @x6 (BoxInt 0)) (BoxBool true))
                                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x10
                                              (Prims.list
                                               uu___5741
                                               x_0c984b3176de06410487025dfa328601_1))
                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(117,10-117,45); use=Pulse.Lib.Sort.Merge.Spec.fst(117,10-117,45)
                                             (=
                                              (FStar.List.Tot.Base.append
                                               uu___5741
                                               x_0c984b3176de06410487025dfa328601_1
                                               x_4e3f82035e4cac414cb374064ec07560_4
                                               (Prims.Cons
                                                uu___5741
                                                x_0c984b3176de06410487025dfa328601_1
                                                @x2
                                                (Prims.Nil
                                                 uu___5741
                                                 x_0c984b3176de06410487025dfa328601_1)))
                                              @x10))
                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(118,15-118,28)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType @x11 Prims.unit)
                                                ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=Pulse.Lib.Sort.Merge.Spec.fst(118,15-118,28)
                                                (=
                                                 (FStar.List.Tot.Base.length
                                                  uu___5741
                                                  x_0c984b3176de06410487025dfa328601_1
                                                  (FStar.List.Tot.Base.op_At
                                                   uu___5741
                                                   x_0c984b3176de06410487025dfa328601_1
                                                   x_4e3f82035e4cac414cb374064ec07560_4
                                                   (Prims.Cons
                                                    uu___5741
                                                    x_0c984b3176de06410487025dfa328601_1
                                                    @x2
                                                    (Prims.Nil
                                                     uu___5741
                                                     x_0c984b3176de06410487025dfa328601_1))))
                                                 (Prims.op_Addition
                                                  (FStar.List.Tot.Base.length
                                                   uu___5741
                                                   x_0c984b3176de06410487025dfa328601_1
                                                   x_4e3f82035e4cac414cb374064ec07560_4)
                                                  (FStar.List.Tot.Base.length
                                                   uu___5741
                                                   x_0c984b3176de06410487025dfa328601_1
                                                   (Prims.Cons
                                                    uu___5741
                                                    x_0c984b3176de06410487025dfa328601_1
                                                    @x2
                                                    (Prims.Nil
                                                     uu___5741
                                                     x_0c984b3176de06410487025dfa328601_1))))))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(119,15-119,27)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x12 Prims.unit)
                                                   ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=Pulse.Lib.Sort.Merge.Spec.fst(119,15-119,27)
                                                   (=
                                                    (FStar.List.Tot.Base.op_At
                                                     uu___5741
                                                     x_0c984b3176de06410487025dfa328601_1
                                                     x_4e3f82035e4cac414cb374064ec07560_4
                                                     (FStar.List.Tot.Base.op_At
                                                      uu___5741
                                                      x_0c984b3176de06410487025dfa328601_1
                                                      x_4e3f82035e4cac414cb374064ec07560_5
                                                      x_4e3f82035e4cac414cb374064ec07560_6))
                                                    (FStar.List.Tot.Base.op_At
                                                     uu___5741
                                                     x_0c984b3176de06410487025dfa328601_1
                                                     (FStar.List.Tot.Base.op_At
                                                      uu___5741
                                                      x_0c984b3176de06410487025dfa328601_1
                                                      x_4e3f82035e4cac414cb374064ec07560_4
                                                      x_4e3f82035e4cac414cb374064ec07560_5)
                                                     x_4e3f82035e4cac414cb374064ec07560_6)))
                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(120,15-120,27)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x13 Prims.unit)
                                                      ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=Pulse.Lib.Sort.Merge.Spec.fst(120,15-120,27)
                                                      (=
                                                       (FStar.List.Tot.Base.op_At
                                                        uu___5741
                                                        x_0c984b3176de06410487025dfa328601_1
                                                        x_4e3f82035e4cac414cb374064ec07560_4
                                                        (FStar.List.Tot.Base.op_At
                                                         uu___5741
                                                         x_0c984b3176de06410487025dfa328601_1
                                                         (Prims.Cons
                                                          uu___5741
                                                          x_0c984b3176de06410487025dfa328601_1
                                                          @x2
                                                          (Prims.Nil
                                                           uu___5741
                                                           x_0c984b3176de06410487025dfa328601_1))
                                                         @x3))
                                                       (FStar.List.Tot.Base.op_At
                                                        uu___5741
                                                        x_0c984b3176de06410487025dfa328601_1
                                                        (FStar.List.Tot.Base.op_At
                                                         uu___5741
                                                         x_0c984b3176de06410487025dfa328601_1
                                                         x_4e3f82035e4cac414cb374064ec07560_4
                                                         (Prims.Cons
                                                          uu___5741
                                                          x_0c984b3176de06410487025dfa328601_1
                                                          @x2
                                                          (Prims.Nil
                                                           uu___5741
                                                           x_0c984b3176de06410487025dfa328601_1)))
                                                        @x3)))
                                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(121,15-121,27)
                                                     (forall ((@x14 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x14 Prims.unit)
                                                         ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=Pulse.Lib.Sort.Merge.Spec.fst(121,15-121,27)
                                                         (=
                                                          (FStar.List.Tot.Base.op_At
                                                           uu___5741
                                                           x_0c984b3176de06410487025dfa328601_1
                                                           @x10
                                                           (FStar.List.Tot.Base.op_At
                                                            uu___5741
                                                            x_0c984b3176de06410487025dfa328601_1
                                                            @x3
                                                            x_4e3f82035e4cac414cb374064ec07560_6))
                                                          (FStar.List.Tot.Base.op_At
                                                           uu___5741
                                                           x_0c984b3176de06410487025dfa328601_1
                                                           (FStar.List.Tot.Base.op_At
                                                            uu___5741
                                                            x_0c984b3176de06410487025dfa328601_1
                                                            @x10
                                                            @x3)
                                                           x_4e3f82035e4cac414cb374064ec07560_6)))
                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(122,15-122,27)
                                                        (forall ((@x15 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x15 Prims.unit)
                                                            ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=Pulse.Lib.Sort.Merge.Spec.fst(122,15-122,27)
                                                            (=
                                                             (FStar.List.Tot.Base.op_At
                                                              uu___5741
                                                              x_0c984b3176de06410487025dfa328601_1
                                                              x_4e3f82035e4cac414cb374064ec07560_4
                                                              (FStar.List.Tot.Base.op_At
                                                               uu___5741
                                                               x_0c984b3176de06410487025dfa328601_1
                                                               (Prims.Cons
                                                                uu___5741
                                                                x_0c984b3176de06410487025dfa328601_1
                                                                @x2
                                                                (Prims.Nil
                                                                 uu___5741
                                                                 x_0c984b3176de06410487025dfa328601_1))
                                                               x_4e3f82035e4cac414cb374064ec07560_6))
                                                             (FStar.List.Tot.Base.op_At
                                                              uu___5741
                                                              x_0c984b3176de06410487025dfa328601_1
                                                              (FStar.List.Tot.Base.op_At
                                                               uu___5741
                                                               x_0c984b3176de06410487025dfa328601_1
                                                               x_4e3f82035e4cac414cb374064ec07560_4
                                                               (Prims.Cons
                                                                uu___5741
                                                                x_0c984b3176de06410487025dfa328601_1
                                                                @x2
                                                                (Prims.Nil
                                                                 uu___5741
                                                                 x_0c984b3176de06410487025dfa328601_1)))
                                                              x_4e3f82035e4cac414cb374064ec07560_6)))
                                                           ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(123,6-123,29)
                                                           (and
                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(123,6-123,29)
                                                            (or
                                                             label_7
                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(123,6-123,29)
                                                             (BoxBool_proj_0
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.List.Tot.Properties.sorted@tok
                                                                  uu___5741)
                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                               (FStar.List.Tot.Base.append
                                                                uu___5741
                                                                x_0c984b3176de06410487025dfa328601_1
                                                                @x10
                                                                @x3))))
                                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(123,6-123,29)
                                                            (forall ((@x16 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x16 Prims.unit)
                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(123,6-123,29)
                                                                (BoxBool_proj_0
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.List.Tot.Properties.sorted@tok
                                                                     uu___5741)
                                                                    x_0c984b3176de06410487025dfa328601_1)
                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                  @x10))
                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(123,6-123,29)
                                                                (BoxBool_proj_0
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.List.Tot.Properties.sorted@tok
                                                                     uu___5741)
                                                                    x_0c984b3176de06410487025dfa328601_1)
                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                  @x3)))
                                                               ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(124,6-124,29)
                                                               (and
                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(124,6-124,29)
                                                                (or
                                                                 label_8
                                                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(124,6-124,29)
                                                                 (BoxBool_proj_0
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (FStar.List.Tot.Properties.sorted@tok
                                                                      uu___5741)
                                                                     x_0c984b3176de06410487025dfa328601_1)
                                                                    x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                   (FStar.List.Tot.Base.append
                                                                    uu___5741
                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                    x_4e3f82035e4cac414cb374064ec07560_4
                                                                    x_4e3f82035e4cac414cb374064ec07560_6))))
                                                                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(124,6-124,29)
                                                                (forall ((@x17 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x17 Prims.unit)
                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(124,6-124,29)
                                                                    (BoxBool_proj_0
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.List.Tot.Properties.sorted@tok
                                                                         uu___5741)
                                                                        x_0c984b3176de06410487025dfa328601_1)
                                                                       x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                      x_4e3f82035e4cac414cb374064ec07560_4))
                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(124,6-124,29)
                                                                    (BoxBool_proj_0
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.List.Tot.Properties.sorted@tok
                                                                         uu___5741)
                                                                        x_0c984b3176de06410487025dfa328601_1)
                                                                       x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                      x_4e3f82035e4cac414cb374064ec07560_6)))
                                                                   ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                   (and
                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                    (or
                                                                     label_9
                                                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                     (BoxBool_proj_0
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (FStar.List.Tot.Properties.sorted@tok
                                                                          uu___5741)
                                                                         x_0c984b3176de06410487025dfa328601_1)
                                                                        x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                       (FStar.List.Tot.Base.append
                                                                        uu___5741
                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                        x_4e3f82035e4cac414cb374064ec07560_4
                                                                        (Prims.Cons
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x2
                                                                         (Prims.Nil
                                                                          uu___5741
                                                                          x_0c984b3176de06410487025dfa328601_1))))))
                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                    (or
                                                                     label_10
                                                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                     (BoxBool_proj_0
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (FStar.List.Tot.Properties.sorted@tok
                                                                          uu___5741)
                                                                         x_0c984b3176de06410487025dfa328601_1)
                                                                        x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                       (FStar.List.Tot.Base.append
                                                                        uu___5741
                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                        (Prims.Cons
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x2
                                                                         (Prims.Nil
                                                                          uu___5741
                                                                          x_0c984b3176de06410487025dfa328601_1))
                                                                        x_4e3f82035e4cac414cb374064ec07560_6))))
                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                    (or
                                                                     label_11
                                                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                     (BoxBool_proj_0
                                                                      (Prims.uu___is_Cons
                                                                       uu___5741
                                                                       x_0c984b3176de06410487025dfa328601_1
                                                                       (Prims.Cons
                                                                        uu___5741
                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                        @x2
                                                                        (Prims.Nil
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1)))))
                                                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                    (forall ((@x18 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x18 Prims.unit)
                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(54,11-56,3); use=Pulse.Lib.Sort.Merge.Spec.fst(125,6-125,36)
                                                                        (BoxBool_proj_0
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (FStar.List.Tot.Properties.sorted@tok
                                                                             uu___5741)
                                                                            x_0c984b3176de06410487025dfa328601_1)
                                                                           x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                          (FStar.List.Tot.Base.append
                                                                           uu___5741
                                                                           x_0c984b3176de06410487025dfa328601_1
                                                                           x_4e3f82035e4cac414cb374064ec07560_4
                                                                           (FStar.List.Tot.Base.append
                                                                            uu___5741
                                                                            x_0c984b3176de06410487025dfa328601_1
                                                                            (Prims.Cons
                                                                             uu___5741
                                                                             x_0c984b3176de06410487025dfa328601_1
                                                                             @x2
                                                                             (Prims.Nil
                                                                              uu___5741
                                                                              x_0c984b3176de06410487025dfa328601_1))
                                                                            x_4e3f82035e4cac414cb374064ec07560_6)))))
                                                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                                                       (and
                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(126,49-126,51)
                                                                        (or
                                                                         label_12
                                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(126,49-126,51)
                                                                         (Valid
                                                                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(126,49-126,51)
                                                                          (Prims.precedes
                                                                           U_zero
                                                                           U_zero
                                                                           Prims.int
                                                                           Prims.int
                                                                           (Prims.op_Addition
                                                                            (FStar.List.Tot.Base.length
                                                                             uu___5741
                                                                             x_0c984b3176de06410487025dfa328601_1
                                                                             @x3)
                                                                            (FStar.List.Tot.Base.length
                                                                             uu___5741
                                                                             x_0c984b3176de06410487025dfa328601_1
                                                                             x_4e3f82035e4cac414cb374064ec07560_6))
                                                                           (Prims.op_Addition
                                                                            (FStar.List.Tot.Base.length
                                                                             uu___5741
                                                                             x_0c984b3176de06410487025dfa328601_1
                                                                             x_4e3f82035e4cac414cb374064ec07560_5)
                                                                            (FStar.List.Tot.Base.length
                                                                             uu___5741
                                                                             x_0c984b3176de06410487025dfa328601_1
                                                                             x_4e3f82035e4cac414cb374064ec07560_6)))))
                                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                                                        (forall ((@x19 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x19
                                                                             (Prims.list
                                                                              uu___5741
                                                                              x_0c984b3176de06410487025dfa328601_1))
                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(86,3-86,5); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                                                            (=
                                                                             x_4e3f82035e4cac414cb374064ec07560_6
                                                                             @x19))
                                                                           ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                           (and
                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,4-89,59); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                            (forall
                                                                              ((@x20 Term)
                                                                               (@x21 Term)
                                                                               (@x22 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x20
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                (HasType
                                                                                 @x21
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                (HasType
                                                                                 @x22
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,21-89,30); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                (BoxBool_proj_0
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                   @x20)
                                                                                  @x21))
                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,34-89,43); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                (BoxBool_proj_0
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                   @x21)
                                                                                  @x22)))
                                                                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,49-89,58); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                               (or
                                                                                label_13
                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,49-89,58); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                (BoxBool_proj_0
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                   @x20)
                                                                                  @x22))))
                                                                              :qid @query.36))
                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,4-90,49); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                            (forall
                                                                              ((@x20 Term)
                                                                               (@x21 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x20
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                (HasType
                                                                                 @x21
                                                                                 x_0c984b3176de06410487025dfa328601_1))
                                                                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,18-90,48); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                               (or
                                                                                label_14
                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,18-90,48); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                (=
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                   @x20)
                                                                                  @x21)
                                                                                 (Prims.op_LessThan
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    x_3266cda86fc907751df5325d6f31ab01_3
                                                                                    @x20)
                                                                                   @x21)
                                                                                  (BoxInt 0)))))
                                                                              :qid @query.37))
                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,4-91,57); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                            (forall
                                                                              ((@x20 Term)
                                                                               (@x21 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x20
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                (HasType
                                                                                 @x21
                                                                                 x_0c984b3176de06410487025dfa328601_1))
                                                                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,18-91,56); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                               (or
                                                                                label_15
                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,18-91,56); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                (iff
                                                                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,19-91,34); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                 (<
                                                                                  (BoxInt_proj_0
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     x_3266cda86fc907751df5325d6f31ab01_3
                                                                                     @x20)
                                                                                    @x21))
                                                                                  (BoxInt_proj_0
                                                                                   (BoxInt 0)))
                                                                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,40-91,55); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                 (>
                                                                                  (BoxInt_proj_0
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     x_3266cda86fc907751df5325d6f31ab01_3
                                                                                     @x21)
                                                                                    @x20))
                                                                                  (BoxInt_proj_0
                                                                                   (BoxInt 0))))))
                                                                              :qid @query.38))
                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(92,4-92,53); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                            (or
                                                                             label_16
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(92,4-92,53); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                             (BoxBool_proj_0
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (FStar.List.Tot.Properties.sorted@tok
                                                                                  uu___5741)
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                               (FStar.List.Tot.Base.append
                                                                                uu___5741
                                                                                x_0c984b3176de06410487025dfa328601_1
                                                                                @x10
                                                                                @x3))))
                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(93,4-93,53); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                            (or
                                                                             label_17
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(93,4-93,53); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                             (BoxBool_proj_0
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (FStar.List.Tot.Properties.sorted@tok
                                                                                  uu___5741)
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                               (FStar.List.Tot.Base.append
                                                                                uu___5741
                                                                                x_0c984b3176de06410487025dfa328601_1
                                                                                @x10
                                                                                x_4e3f82035e4cac414cb374064ec07560_6))))
                                                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                            (forall ((@x20 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x20
                                                                                 Prims.unit)
                                                                                (let
                                                                                  ((@lb21
                                                                                    (Pulse.Lib.Sort.Merge.Spec.spec_merge
                                                                                     uu___5741
                                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                                     x_3266cda86fc907751df5325d6f31ab01_3
                                                                                     @x10
                                                                                     @x3
                                                                                     x_4e3f82035e4cac414cb374064ec07560_6)))
                                                                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-102,5); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                 (and
                                                                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-97,89); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                  (=
                                                                                   (FStar.List.Tot.Base.length
                                                                                    uu___5741
                                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                                    (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                     @lb21))
                                                                                   (Prims.op_Addition
                                                                                    (Prims.op_Addition
                                                                                     (FStar.List.Tot.Base.length
                                                                                      uu___5741
                                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                                      @x10)
                                                                                     (FStar.List.Tot.Base.length
                                                                                      uu___5741
                                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                                      @x3))
                                                                                    (FStar.List.Tot.Base.length
                                                                                     uu___5741
                                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                                     x_4e3f82035e4cac414cb374064ec07560_6)))
                                                                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,4-98,108); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                  (forall
                                                                                    ((@x22 Term))
                                                                                   (! (implies
                                                                                     (HasType
                                                                                      @x22
                                                                                      x_0c984b3176de06410487025dfa328601_1)
                                                                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                     (iff
                                                                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,35); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                      (Valid
                                                                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,35); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                       (FStar.List.Tot.Base.memP
                                                                                        uu___5741
                                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                                        @x22
                                                                                        (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                         @lb21)))
                                                                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,41-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                      (Valid
                                                                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,41-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                       (FStar.List.Tot.Base.memP
                                                                                        uu___5741
                                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                                        @x22
                                                                                        (FStar.List.Tot.Base.append
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         @x10
                                                                                         (FStar.List.Tot.Base.append
                                                                                          uu___5741
                                                                                          x_0c984b3176de06410487025dfa328601_1
                                                                                          @x3
                                                                                          x_4e3f82035e4cac414cb374064ec07560_6))))))
                                                                                    :qid @query.40))
                                                                                  (let
                                                                                    ((@lb22
                                                                                      (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                       @lb21)))
                                                                                   (ite
                                                                                    (=
                                                                                     @lb22
                                                                                     (BoxBool true))
                                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(100,9-100,34); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                    (BoxBool_proj_0
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (FStar.List.Tot.Properties.sorted@tok
                                                                                         uu___5741)
                                                                                        x_0c984b3176de06410487025dfa328601_1)
                                                                                       x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                      (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                       @lb21)))
                                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,9-101,90); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                    (exists
                                                                                      ((@x23 Term)
                                                                                       (@x24 Term))
                                                                                     (! (and
                                                                                       (HasType
                                                                                        @x23
                                                                                        x_0c984b3176de06410487025dfa328601_1)
                                                                                       (HasType
                                                                                        @x24
                                                                                        x_0c984b3176de06410487025dfa328601_1)
                                                                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,25-101,44); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                       (Valid
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,25-101,44); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                        (FStar.List.Tot.Base.memP
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         @x23
                                                                                         @x3))
                                                                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,48-101,67); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                       (Valid
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,48-101,67); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                        (FStar.List.Tot.Base.memP
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         @x24
                                                                                         x_4e3f82035e4cac414cb374064ec07560_6))
                                                                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,71-101,89); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                       (=
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          x_3266cda86fc907751df5325d6f31ab01_3
                                                                                          @x23)
                                                                                         @x24)
                                                                                        (BoxInt 0)))
                                                                                      :qid @query.41)))))))
                                                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                               (Valid
                                                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(126,6-126,24)
                                                                                (ApplyTT @x9 @x20)))
                                                                              :qid @query.39))))
                                                                          :qid @query.35))))
                                                                      :qid @query.34))))
                                                                  :qid @query.33))))
                                                              :qid @query.32))))
                                                          :qid @query.31)))
                                                       :qid @query.30)))
                                                    :qid @query.29)))
                                                 :qid @query.28)))
                                              :qid @query.27)))
                                           :qid @query.26)))
                                        (implies
                                         ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                         (not
                                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(115,12-115,17); use=Pulse.Lib.Sort.Merge.Spec.fst(115,12-115,17)
                                          (= (Prims.op_LessThan @x6 (BoxInt 0)) (BoxBool true)))
                                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 Prims.bool)
                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(115,12-141,51); use=Pulse.Lib.Sort.Merge.Spec.fst(115,12-141,51)
                                             (= (Prims.op_LessThan @x6 (BoxInt 0)) @x10))
                                            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x11
                                                 (Prims.list
                                                  uu___5741
                                                  x_0c984b3176de06410487025dfa328601_1))
                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(129,10-129,45); use=Pulse.Lib.Sort.Merge.Spec.fst(129,10-129,45)
                                                (=
                                                 (FStar.List.Tot.Base.append
                                                  uu___5741
                                                  x_0c984b3176de06410487025dfa328601_1
                                                  x_4e3f82035e4cac414cb374064ec07560_4
                                                  (Prims.Cons
                                                   uu___5741
                                                   x_0c984b3176de06410487025dfa328601_1
                                                   @x4
                                                   (Prims.Nil
                                                    uu___5741
                                                    x_0c984b3176de06410487025dfa328601_1)))
                                                 @x11))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(130,15-130,28)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x12 Prims.unit)
                                                   ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=Pulse.Lib.Sort.Merge.Spec.fst(130,15-130,28)
                                                   (=
                                                    (FStar.List.Tot.Base.length
                                                     uu___5741
                                                     x_0c984b3176de06410487025dfa328601_1
                                                     (FStar.List.Tot.Base.op_At
                                                      uu___5741
                                                      x_0c984b3176de06410487025dfa328601_1
                                                      x_4e3f82035e4cac414cb374064ec07560_4
                                                      (Prims.Cons
                                                       uu___5741
                                                       x_0c984b3176de06410487025dfa328601_1
                                                       @x4
                                                       (Prims.Nil
                                                        uu___5741
                                                        x_0c984b3176de06410487025dfa328601_1))))
                                                    (Prims.op_Addition
                                                     (FStar.List.Tot.Base.length
                                                      uu___5741
                                                      x_0c984b3176de06410487025dfa328601_1
                                                      x_4e3f82035e4cac414cb374064ec07560_4)
                                                     (FStar.List.Tot.Base.length
                                                      uu___5741
                                                      x_0c984b3176de06410487025dfa328601_1
                                                      (Prims.Cons
                                                       uu___5741
                                                       x_0c984b3176de06410487025dfa328601_1
                                                       @x4
                                                       (Prims.Nil
                                                        uu___5741
                                                        x_0c984b3176de06410487025dfa328601_1))))))
                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x13 Prims.unit)
                                                      ;; def=FStar.List.Tot.Properties.fsti(163,32-163,97); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (HasType
                                                          @x14
                                                          x_0c984b3176de06410487025dfa328601_1)
                                                         ;; def=FStar.List.Tot.Properties.fsti(163,43-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                         (iff
                                                          ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                          (Valid
                                                           ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                           (FStar.List.Tot.Base.memP
                                                            uu___5741
                                                            x_0c984b3176de06410487025dfa328601_1
                                                            @x14
                                                            (FStar.List.Tot.Base.append
                                                             uu___5741
                                                             x_0c984b3176de06410487025dfa328601_1
                                                             x_4e3f82035e4cac414cb374064ec07560_5
                                                             x_4e3f82035e4cac414cb374064ec07560_6)))
                                                          ;; def=FStar.List.Tot.Properties.fsti(163,72-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                          (or
                                                           ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                           (Valid
                                                            ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                            (FStar.List.Tot.Base.memP
                                                             uu___5741
                                                             x_0c984b3176de06410487025dfa328601_1
                                                             @x14
                                                             x_4e3f82035e4cac414cb374064ec07560_5))
                                                           ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                           (Valid
                                                            ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(131,15-131,33)
                                                            (FStar.List.Tot.Base.memP
                                                             uu___5741
                                                             x_0c984b3176de06410487025dfa328601_1
                                                             @x14
                                                             x_4e3f82035e4cac414cb374064ec07560_6)))))
                                                        :qid @query.46)))
                                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                     (forall ((@x14 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x14 Prims.unit)
                                                         ;; def=FStar.List.Tot.Properties.fsti(163,32-163,97); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                         (forall ((@x15 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x15
                                                             x_0c984b3176de06410487025dfa328601_1)
                                                            ;; def=FStar.List.Tot.Properties.fsti(163,43-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                            (iff
                                                             ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                             (Valid
                                                              ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                              (FStar.List.Tot.Base.memP
                                                               uu___5741
                                                               x_0c984b3176de06410487025dfa328601_1
                                                               @x15
                                                               (FStar.List.Tot.Base.append
                                                                uu___5741
                                                                x_0c984b3176de06410487025dfa328601_1
                                                                x_4e3f82035e4cac414cb374064ec07560_4
                                                                (FStar.List.Tot.Base.append
                                                                 uu___5741
                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                 x_4e3f82035e4cac414cb374064ec07560_5
                                                                 x_4e3f82035e4cac414cb374064ec07560_6))))
                                                             ;; def=FStar.List.Tot.Properties.fsti(163,72-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                             (or
                                                              ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                              (Valid
                                                               ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                               (FStar.List.Tot.Base.memP
                                                                uu___5741
                                                                x_0c984b3176de06410487025dfa328601_1
                                                                @x15
                                                                x_4e3f82035e4cac414cb374064ec07560_4))
                                                              ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                              (Valid
                                                               ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(132,15-132,33)
                                                               (FStar.List.Tot.Base.memP
                                                                uu___5741
                                                                x_0c984b3176de06410487025dfa328601_1
                                                                @x15
                                                                (FStar.List.Tot.Base.append
                                                                 uu___5741
                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                 x_4e3f82035e4cac414cb374064ec07560_5
                                                                 x_4e3f82035e4cac414cb374064ec07560_6))))))
                                                           :qid @query.48)))
                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                        (forall ((@x15 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x15 Prims.unit)
                                                            ;; def=FStar.List.Tot.Properties.fsti(163,32-163,97); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                            (forall ((@x16 Term))
                                                             (! (implies
                                                               (HasType
                                                                @x16
                                                                x_0c984b3176de06410487025dfa328601_1)
                                                               ;; def=FStar.List.Tot.Properties.fsti(163,43-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                               (iff
                                                                ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                (Valid
                                                                 ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                 (FStar.List.Tot.Base.memP
                                                                  uu___5741
                                                                  x_0c984b3176de06410487025dfa328601_1
                                                                  @x16
                                                                  (FStar.List.Tot.Base.append
                                                                   uu___5741
                                                                   x_0c984b3176de06410487025dfa328601_1
                                                                   x_4e3f82035e4cac414cb374064ec07560_4
                                                                   (Prims.Cons
                                                                    uu___5741
                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                    @x4
                                                                    (Prims.Nil
                                                                     uu___5741
                                                                     x_0c984b3176de06410487025dfa328601_1)))))
                                                                ;; def=FStar.List.Tot.Properties.fsti(163,72-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                (or
                                                                 ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                 (Valid
                                                                  ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                  (FStar.List.Tot.Base.memP
                                                                   uu___5741
                                                                   x_0c984b3176de06410487025dfa328601_1
                                                                   @x16
                                                                   x_4e3f82035e4cac414cb374064ec07560_4))
                                                                 ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                 (Valid
                                                                  ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(133,15-133,33)
                                                                  (FStar.List.Tot.Base.memP
                                                                   uu___5741
                                                                   x_0c984b3176de06410487025dfa328601_1
                                                                   @x16
                                                                   (Prims.Cons
                                                                    uu___5741
                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                    @x4
                                                                    (Prims.Nil
                                                                     uu___5741
                                                                     x_0c984b3176de06410487025dfa328601_1)))))))
                                                              :qid @query.50)))
                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                           (forall ((@x16 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x16 Prims.unit)
                                                               ;; def=FStar.List.Tot.Properties.fsti(163,32-163,97); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                               (forall ((@x17 Term))
                                                                (! (implies
                                                                  (HasType
                                                                   @x17
                                                                   x_0c984b3176de06410487025dfa328601_1)
                                                                  ;; def=FStar.List.Tot.Properties.fsti(163,43-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                  (iff
                                                                   ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                   (Valid
                                                                    ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                    (FStar.List.Tot.Base.memP
                                                                     uu___5741
                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                     @x17
                                                                     (FStar.List.Tot.Base.append
                                                                      uu___5741
                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                      x_4e3f82035e4cac414cb374064ec07560_5
                                                                      @x5)))
                                                                   ;; def=FStar.List.Tot.Properties.fsti(163,72-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                   (or
                                                                    ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                    (Valid
                                                                     ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                     (FStar.List.Tot.Base.memP
                                                                      uu___5741
                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                      @x17
                                                                      x_4e3f82035e4cac414cb374064ec07560_5))
                                                                    ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                    (Valid
                                                                     ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(134,15-134,33)
                                                                     (FStar.List.Tot.Base.memP
                                                                      uu___5741
                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                      @x17
                                                                      @x5)))))
                                                                 :qid @query.52)))
                                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                              (forall ((@x17 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x17 Prims.unit)
                                                                  ;; def=FStar.List.Tot.Properties.fsti(163,32-163,97); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                  (forall ((@x18 Term))
                                                                   (! (implies
                                                                     (HasType
                                                                      @x18
                                                                      x_0c984b3176de06410487025dfa328601_1)
                                                                     ;; def=FStar.List.Tot.Properties.fsti(163,43-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                     (iff
                                                                      ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                      (Valid
                                                                       ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                       (FStar.List.Tot.Base.memP
                                                                        uu___5741
                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                        @x18
                                                                        (FStar.List.Tot.Base.append
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x11
                                                                         (FStar.List.Tot.Base.append
                                                                          uu___5741
                                                                          x_0c984b3176de06410487025dfa328601_1
                                                                          x_4e3f82035e4cac414cb374064ec07560_5
                                                                          @x5))))
                                                                      ;; def=FStar.List.Tot.Properties.fsti(163,72-163,96); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                      (or
                                                                       ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                       (Valid
                                                                        ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                        (FStar.List.Tot.Base.memP
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x18
                                                                         @x11))
                                                                       ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                       (Valid
                                                                        ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.Sort.Merge.Spec.fst(135,15-135,33)
                                                                        (FStar.List.Tot.Base.memP
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x18
                                                                         (FStar.List.Tot.Base.append
                                                                          uu___5741
                                                                          x_0c984b3176de06410487025dfa328601_1
                                                                          x_4e3f82035e4cac414cb374064ec07560_5
                                                                          @x5))))))
                                                                    :qid @query.54)))
                                                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(136,15-136,27)
                                                                 (forall ((@x18 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x18 Prims.unit)
                                                                     ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=Pulse.Lib.Sort.Merge.Spec.fst(136,15-136,27)
                                                                     (=
                                                                      (FStar.List.Tot.Base.op_At
                                                                       uu___5741
                                                                       x_0c984b3176de06410487025dfa328601_1
                                                                       x_4e3f82035e4cac414cb374064ec07560_4
                                                                       (FStar.List.Tot.Base.op_At
                                                                        uu___5741
                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                        (Prims.Cons
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x4
                                                                         (Prims.Nil
                                                                          uu___5741
                                                                          x_0c984b3176de06410487025dfa328601_1))
                                                                        @x5))
                                                                      (FStar.List.Tot.Base.op_At
                                                                       uu___5741
                                                                       x_0c984b3176de06410487025dfa328601_1
                                                                       (FStar.List.Tot.Base.op_At
                                                                        uu___5741
                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                        x_4e3f82035e4cac414cb374064ec07560_4
                                                                        (Prims.Cons
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x4
                                                                         (Prims.Nil
                                                                          uu___5741
                                                                          x_0c984b3176de06410487025dfa328601_1)))
                                                                       @x5)))
                                                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(137,6-137,29)
                                                                    (and
                                                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(137,6-137,29)
                                                                     (or
                                                                      label_18
                                                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(137,6-137,29)
                                                                      (BoxBool_proj_0
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.List.Tot.Properties.sorted@tok
                                                                           uu___5741)
                                                                          x_0c984b3176de06410487025dfa328601_1)
                                                                         x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                        (FStar.List.Tot.Base.append
                                                                         uu___5741
                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                         @x11
                                                                         @x5))))
                                                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(137,6-137,29)
                                                                     (forall ((@x19 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x19 Prims.unit)
                                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(137,6-137,29)
                                                                         (BoxBool_proj_0
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (FStar.List.Tot.Properties.sorted@tok
                                                                              uu___5741)
                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                            x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                           @x11))
                                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(137,6-137,29)
                                                                         (BoxBool_proj_0
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (FStar.List.Tot.Properties.sorted@tok
                                                                              uu___5741)
                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                            x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                           @x5)))
                                                                        ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(138,6-138,29)
                                                                        (and
                                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(138,6-138,29)
                                                                         (or
                                                                          label_19
                                                                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(32,12-32,61); use=Pulse.Lib.Sort.Merge.Spec.fst(138,6-138,29)
                                                                          (BoxBool_proj_0
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (FStar.List.Tot.Properties.sorted@tok
                                                                               uu___5741)
                                                                              x_0c984b3176de06410487025dfa328601_1)
                                                                             x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                            (FStar.List.Tot.Base.append
                                                                             uu___5741
                                                                             x_0c984b3176de06410487025dfa328601_1
                                                                             x_4e3f82035e4cac414cb374064ec07560_4
                                                                             x_4e3f82035e4cac414cb374064ec07560_5))))
                                                                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(138,6-138,29)
                                                                         (forall ((@x20 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x20
                                                                              Prims.unit)
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(34,4-34,28); use=Pulse.Lib.Sort.Merge.Spec.fst(138,6-138,29)
                                                                             (BoxBool_proj_0
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (FStar.List.Tot.Properties.sorted@tok
                                                                                  uu___5741)
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                               x_4e3f82035e4cac414cb374064ec07560_4))
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(35,4-35,28); use=Pulse.Lib.Sort.Merge.Spec.fst(138,6-138,29)
                                                                             (BoxBool_proj_0
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (FStar.List.Tot.Properties.sorted@tok
                                                                                  uu___5741)
                                                                                 x_0c984b3176de06410487025dfa328601_1)
                                                                                x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                               x_4e3f82035e4cac414cb374064ec07560_5)))
                                                                            ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                            (and
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                             (or
                                                                              label_20
                                                                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(50,4-50,51); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                              (BoxBool_proj_0
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (FStar.List.Tot.Properties.sorted@tok
                                                                                   uu___5741)
                                                                                  x_0c984b3176de06410487025dfa328601_1)
                                                                                 x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                (FStar.List.Tot.Base.append
                                                                                 uu___5741
                                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                                 x_4e3f82035e4cac414cb374064ec07560_4
                                                                                 (Prims.Cons
                                                                                  uu___5741
                                                                                  x_0c984b3176de06410487025dfa328601_1
                                                                                  @x4
                                                                                  (Prims.Nil
                                                                                   uu___5741
                                                                                   x_0c984b3176de06410487025dfa328601_1))))))
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                             (or
                                                                              label_21
                                                                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(51,4-51,51); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                              (BoxBool_proj_0
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (FStar.List.Tot.Properties.sorted@tok
                                                                                   uu___5741)
                                                                                  x_0c984b3176de06410487025dfa328601_1)
                                                                                 x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                (FStar.List.Tot.Base.append
                                                                                 uu___5741
                                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                                 (Prims.Cons
                                                                                  uu___5741
                                                                                  x_0c984b3176de06410487025dfa328601_1
                                                                                  @x4
                                                                                  (Prims.Nil
                                                                                   uu___5741
                                                                                   x_0c984b3176de06410487025dfa328601_1))
                                                                                 x_4e3f82035e4cac414cb374064ec07560_5))))
                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                             (or
                                                                              label_22
                                                                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(52,4-52,12); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                              (BoxBool_proj_0
                                                                               (Prims.uu___is_Cons
                                                                                uu___5741
                                                                                x_0c984b3176de06410487025dfa328601_1
                                                                                (Prims.Cons
                                                                                 uu___5741
                                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                                 @x4
                                                                                 (Prims.Nil
                                                                                  uu___5741
                                                                                  x_0c984b3176de06410487025dfa328601_1)))))
                                                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                             (forall ((@x21 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x21
                                                                                  Prims.unit)
                                                                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(54,11-56,3); use=Pulse.Lib.Sort.Merge.Spec.fst(139,6-139,36)
                                                                                 (BoxBool_proj_0
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     (FStar.List.Tot.Properties.sorted@tok
                                                                                      uu___5741)
                                                                                     x_0c984b3176de06410487025dfa328601_1)
                                                                                    x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                   (FStar.List.Tot.Base.append
                                                                                    uu___5741
                                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                                    x_4e3f82035e4cac414cb374064ec07560_4
                                                                                    (FStar.List.Tot.Base.append
                                                                                     uu___5741
                                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                                     (Prims.Cons
                                                                                      uu___5741
                                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                                      @x4
                                                                                      (Prims.Nil
                                                                                       uu___5741
                                                                                       x_0c984b3176de06410487025dfa328601_1))
                                                                                     x_4e3f82035e4cac414cb374064ec07560_5)))))
                                                                                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(140,15-140,27)
                                                                                (forall
                                                                                  ((@x22 Term))
                                                                                 (! (implies
                                                                                   (and
                                                                                    (HasType
                                                                                     @x22
                                                                                     Prims.unit)
                                                                                    ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=Pulse.Lib.Sort.Merge.Spec.fst(140,15-140,27)
                                                                                    (=
                                                                                     (FStar.List.Tot.Base.op_At
                                                                                      uu___5741
                                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                                      x_4e3f82035e4cac414cb374064ec07560_4
                                                                                      (FStar.List.Tot.Base.op_At
                                                                                       uu___5741
                                                                                       x_0c984b3176de06410487025dfa328601_1
                                                                                       (Prims.Cons
                                                                                        uu___5741
                                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                                        @x4
                                                                                        (Prims.Nil
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1))
                                                                                       x_4e3f82035e4cac414cb374064ec07560_5))
                                                                                     (FStar.List.Tot.Base.op_At
                                                                                      uu___5741
                                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                                      (FStar.List.Tot.Base.op_At
                                                                                       uu___5741
                                                                                       x_0c984b3176de06410487025dfa328601_1
                                                                                       x_4e3f82035e4cac414cb374064ec07560_4
                                                                                       (Prims.Cons
                                                                                        uu___5741
                                                                                        x_0c984b3176de06410487025dfa328601_1
                                                                                        @x4
                                                                                        (Prims.Nil
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1)))
                                                                                      x_4e3f82035e4cac414cb374064ec07560_5)))
                                                                                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                                                                   (and
                                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(141,48-141,51)
                                                                                    (or
                                                                                     label_23
                                                                                     ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(141,48-141,51)
                                                                                     (Valid
                                                                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7); use=Pulse.Lib.Sort.Merge.Spec.fst(141,48-141,51)
                                                                                      (Prims.precedes
                                                                                       U_zero
                                                                                       U_zero
                                                                                       Prims.int
                                                                                       Prims.int
                                                                                       (Prims.op_Addition
                                                                                        (FStar.List.Tot.Base.length
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         x_4e3f82035e4cac414cb374064ec07560_5)
                                                                                        (FStar.List.Tot.Base.length
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         @x5))
                                                                                       (Prims.op_Addition
                                                                                        (FStar.List.Tot.Base.length
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         x_4e3f82035e4cac414cb374064ec07560_5)
                                                                                        (FStar.List.Tot.Base.length
                                                                                         uu___5741
                                                                                         x_0c984b3176de06410487025dfa328601_1
                                                                                         x_4e3f82035e4cac414cb374064ec07560_6)))))
                                                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                                                                    (forall
                                                                                      ((@x23 Term))
                                                                                     (! (implies
                                                                                       (and
                                                                                        (HasType
                                                                                         @x23
                                                                                         (Prims.list
                                                                                          uu___5741
                                                                                          x_0c984b3176de06410487025dfa328601_1))
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(86,3-108,24); use=Pulse.Lib.Sort.Merge.Spec.fst(105,2-142,7)
                                                                                        (= @x5 @x23))
                                                                                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                       (and
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,4-89,59); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                        (forall
                                                                                          ((@x24
                                                                                            Term)
                                                                                           (@x25
                                                                                            Term)
                                                                                           (@x26
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x24
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            (HasType
                                                                                             @x25
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            (HasType
                                                                                             @x26
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,21-89,30); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                            (BoxBool_proj_0
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                               @x24)
                                                                                              @x25))
                                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,34-89,43); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                            (BoxBool_proj_0
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                               @x25)
                                                                                              @x26)))
                                                                                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,49-89,58); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                           (or
                                                                                            label_24
                                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(89,49-89,58); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                            (BoxBool_proj_0
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                               @x24)
                                                                                              @x26))))
                                                                                          :qid
                                                                                           @query.61))
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,4-90,49); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                        (forall
                                                                                          ((@x24
                                                                                            Term)
                                                                                           (@x25
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x24
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            (HasType
                                                                                             @x25
                                                                                             x_0c984b3176de06410487025dfa328601_1))
                                                                                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,18-90,48); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                           (or
                                                                                            label_25
                                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(90,18-90,48); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                            (=
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               x_67baa748afcb1998e50321a3e6a31cb9_2
                                                                                               @x24)
                                                                                              @x25)
                                                                                             (Prims.op_LessThan
                                                                                              (ApplyTT
                                                                                               (ApplyTT
                                                                                                x_3266cda86fc907751df5325d6f31ab01_3
                                                                                                @x24)
                                                                                               @x25)
                                                                                              (BoxInt
                                                                                               0)))))
                                                                                          :qid
                                                                                           @query.62))
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,4-91,57); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                        (forall
                                                                                          ((@x24
                                                                                            Term)
                                                                                           (@x25
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x24
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            (HasType
                                                                                             @x25
                                                                                             x_0c984b3176de06410487025dfa328601_1))
                                                                                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,18-91,56); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                           (or
                                                                                            label_26
                                                                                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,18-91,56); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                            (iff
                                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,19-91,34); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                             (<
                                                                                              (BoxInt_proj_0
                                                                                               (ApplyTT
                                                                                                (ApplyTT
                                                                                                 x_3266cda86fc907751df5325d6f31ab01_3
                                                                                                 @x24)
                                                                                                @x25))
                                                                                              (BoxInt_proj_0
                                                                                               (BoxInt
                                                                                                0)))
                                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(91,40-91,55); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                             (>
                                                                                              (BoxInt_proj_0
                                                                                               (ApplyTT
                                                                                                (ApplyTT
                                                                                                 x_3266cda86fc907751df5325d6f31ab01_3
                                                                                                 @x25)
                                                                                                @x24))
                                                                                              (BoxInt_proj_0
                                                                                               (BoxInt
                                                                                                0))))))
                                                                                          :qid
                                                                                           @query.63))
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(92,4-92,53); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                        (or
                                                                                         label_27
                                                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(92,4-92,53); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                         (BoxBool_proj_0
                                                                                          (ApplyTT
                                                                                           (ApplyTT
                                                                                            (ApplyTT
                                                                                             (FStar.List.Tot.Properties.sorted@tok
                                                                                              uu___5741)
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                           (FStar.List.Tot.Base.append
                                                                                            uu___5741
                                                                                            x_0c984b3176de06410487025dfa328601_1
                                                                                            @x11
                                                                                            x_4e3f82035e4cac414cb374064ec07560_5))))
                                                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(93,4-93,53); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                        (or
                                                                                         label_28
                                                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(93,4-93,53); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                         (BoxBool_proj_0
                                                                                          (ApplyTT
                                                                                           (ApplyTT
                                                                                            (ApplyTT
                                                                                             (FStar.List.Tot.Properties.sorted@tok
                                                                                              uu___5741)
                                                                                             x_0c984b3176de06410487025dfa328601_1)
                                                                                            x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                           (FStar.List.Tot.Base.append
                                                                                            uu___5741
                                                                                            x_0c984b3176de06410487025dfa328601_1
                                                                                            @x11
                                                                                            @x5))))
                                                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                        (forall
                                                                                          ((@x24
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x24
                                                                                             Prims.unit)
                                                                                            (let
                                                                                              ((@lb25
                                                                                                (Pulse.Lib.Sort.Merge.Spec.spec_merge
                                                                                                 uu___5741
                                                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                                                 x_3266cda86fc907751df5325d6f31ab01_3
                                                                                                 @x11
                                                                                                 x_4e3f82035e4cac414cb374064ec07560_5
                                                                                                 @x5)))
                                                                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-102,5); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                             (and
                                                                                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(97,4-97,89); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                              (=
                                                                                               (FStar.List.Tot.Base.length
                                                                                                uu___5741
                                                                                                x_0c984b3176de06410487025dfa328601_1
                                                                                                (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                 @lb25))
                                                                                               (Prims.op_Addition
                                                                                                (Prims.op_Addition
                                                                                                 (FStar.List.Tot.Base.length
                                                                                                  uu___5741
                                                                                                  x_0c984b3176de06410487025dfa328601_1
                                                                                                  @x11)
                                                                                                 (FStar.List.Tot.Base.length
                                                                                                  uu___5741
                                                                                                  x_0c984b3176de06410487025dfa328601_1
                                                                                                  x_4e3f82035e4cac414cb374064ec07560_5))
                                                                                                (FStar.List.Tot.Base.length
                                                                                                 uu___5741
                                                                                                 x_0c984b3176de06410487025dfa328601_1
                                                                                                 @x5)))
                                                                                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,4-98,108); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                              (forall
                                                                                                ((@x26
                                                                                                  Term))
                                                                                               (! (implies
                                                                                                 (HasType
                                                                                                  @x26
                                                                                                  x_0c984b3176de06410487025dfa328601_1)
                                                                                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                 (iff
                                                                                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,35); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                  (Valid
                                                                                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,16-98,35); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                   (FStar.List.Tot.Base.memP
                                                                                                    uu___5741
                                                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                                                    @x26
                                                                                                    (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                     @lb25)))
                                                                                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,41-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                  (Valid
                                                                                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(98,41-98,107); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                   (FStar.List.Tot.Base.memP
                                                                                                    uu___5741
                                                                                                    x_0c984b3176de06410487025dfa328601_1
                                                                                                    @x26
                                                                                                    (FStar.List.Tot.Base.append
                                                                                                     uu___5741
                                                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                                                     @x11
                                                                                                     (FStar.List.Tot.Base.append
                                                                                                      uu___5741
                                                                                                      x_0c984b3176de06410487025dfa328601_1
                                                                                                      x_4e3f82035e4cac414cb374064ec07560_5
                                                                                                      @x5))))))
                                                                                                :qid
                                                                                                 @query.65))
                                                                                              (let
                                                                                                ((@lb26
                                                                                                  (FStar.Pervasives.Native.Mktuple2_@_1
                                                                                                   @lb25)))
                                                                                               (ite
                                                                                                (=
                                                                                                 @lb26
                                                                                                 (BoxBool
                                                                                                  true))
                                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(100,9-100,34); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                (BoxBool_proj_0
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (FStar.List.Tot.Properties.sorted@tok
                                                                                                     uu___5741)
                                                                                                    x_0c984b3176de06410487025dfa328601_1)
                                                                                                   x_67baa748afcb1998e50321a3e6a31cb9_2)
                                                                                                  (FStar.Pervasives.Native.Mktuple2_@_2
                                                                                                   @lb25)))
                                                                                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,9-101,90); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                (exists
                                                                                                  ((@x27
                                                                                                    Term)
                                                                                                   (@x28
                                                                                                    Term))
                                                                                                 (! (and
                                                                                                   (HasType
                                                                                                    @x27
                                                                                                    x_0c984b3176de06410487025dfa328601_1)
                                                                                                   (HasType
                                                                                                    @x28
                                                                                                    x_0c984b3176de06410487025dfa328601_1)
                                                                                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,25-101,44); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                   (Valid
                                                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,25-101,44); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                    (FStar.List.Tot.Base.memP
                                                                                                     uu___5741
                                                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                                                     @x27
                                                                                                     x_4e3f82035e4cac414cb374064ec07560_5))
                                                                                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,48-101,67); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                   (Valid
                                                                                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,48-101,67); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                    (FStar.List.Tot.Base.memP
                                                                                                     uu___5741
                                                                                                     x_0c984b3176de06410487025dfa328601_1
                                                                                                     @x28
                                                                                                     @x5))
                                                                                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(101,71-101,89); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                                   (=
                                                                                                    (ApplyTT
                                                                                                     (ApplyTT
                                                                                                      x_3266cda86fc907751df5325d6f31ab01_3
                                                                                                      @x27)
                                                                                                     @x28)
                                                                                                    (BoxInt
                                                                                                     0)))
                                                                                                  :qid
                                                                                                   @query.66)))))))
                                                                                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                           (Valid
                                                                                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(141,6-141,24)
                                                                                            (ApplyTT
                                                                                             @x9
                                                                                             @x24)))
                                                                                          :qid
                                                                                           @query.64))))
                                                                                      :qid @query.60))))
                                                                                  :qid @query.59)))
                                                                               :qid @query.58))))
                                                                           :qid @query.57))))
                                                                       :qid @query.56))))
                                                                   :qid @query.55)))
                                                                :qid @query.53)))
                                                             :qid @query.51)))
                                                          :qid @query.49)))
                                                       :qid @query.47)))
                                                    :qid @query.45)))
                                                 :qid @query.44)))
                                              :qid @query.43)))
                                           :qid @query.42)))))
                                      :qid @query.24)))
                                   :qid @query.23)))))
                              :qid @query.19)))
                           :qid @query.18)))
                        :qid @query.17)))
                     :qid @query.16)))
                  :qid @query.15)))
               :qid @query.14)))))))
        :qid @query.7)))
     :qid @query)))
  :named @query))
(set-option :rlimit 8000000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.spec_merge_correct, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.splitAt (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.splitAt.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
(declare-fun uu___1450 () Universe)
; t : Type (Type)
(declare-fun x_1378c1a5fa8087df888d6af4fdbb3c14_1 () Term)
; binder_x_1378c1a5fa8087df888d6af4fdbb3c14_1
;;; Fact-ids: 
(assert
 (! (HasType x_1378c1a5fa8087df888d6af4fdbb3c14_1 (Tm_type uu___1450))
  :named binder_x_1378c1a5fa8087df888d6af4fdbb3c14_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list t (Prims.list t)
(declare-fun x_f281393b694dd05f714a3094f74a6da4_3 () Term)
; binder_x_f281393b694dd05f714a3094f74a6da4_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f281393b694dd05f714a3094f74a6da4_3
   (Prims.list uu___1450 x_1378c1a5fa8087df888d6af4fdbb3c14_1))
  :named binder_x_f281393b694dd05f714a3094f74a6da4_3))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_splitAt_length (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_splitAt_length@tok (Universe) Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_651e806e93329082b0f6812e21a1ce33 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_651e806e93329082b0f6812e21a1ce33 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_651e806e93329082b0f6812e21a1ce33 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_651e806e93329082b0f6812e21a1ce33))
  :named refinement_kinding_Tm_refine_651e806e93329082b0f6812e21a1ce33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_651e806e93329082b0f6812e21a1ce33 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_1378c1a5fa8087df888d6af4fdbb3c14_1))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
      (or
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
       (Valid
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
        (Prims.precedes
         U_zero
         U_zero
         Prims.nat
         Prims.nat
         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
         x_bb4e1c9af0265270f8e7a5f250f730e2_2))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
       (and
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-148,4); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
        (Valid
         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-148,4); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.nat
          Prims.nat
          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
          x_bb4e1c9af0265270f8e7a5f250f730e2_2))
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
        (Valid
         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 x_1378c1a5fa8087df888d6af4fdbb3c14_1)
          (Prims.list @u2 x_1378c1a5fa8087df888d6af4fdbb3c14_1)
          @x1
          x_f281393b694dd05f714a3094f74a6da4_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_651e806e93329082b0f6812e21a1ce33 @u2)))
    :qid refinement_interpretation_Tm_refine_651e806e93329082b0f6812e21a1ce33))
  :named refinement_interpretation_Tm_refine_651e806e93329082b0f6812e21a1ce33))
; haseq for Tm_refine_651e806e93329082b0f6812e21a1ce33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_651e806e93329082b0f6812e21a1ce33 @u0)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_1378c1a5fa8087df888d6af4fdbb3c14_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_651e806e93329082b0f6812e21a1ce33 @u0))))
    :qid haseqTm_refine_651e806e93329082b0f6812e21a1ce33))
  :named haseqTm_refine_651e806e93329082b0f6812e21a1ce33))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.List.Tot.Base.length l >= n /\
;   (forall (pure_result: Prims.unit).
;       (let l1, l2 = FStar.List.Tot.Base.splitAt n l in
;         FStar.List.Tot.Base.length l1 == n /\
;         FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 ==
;         FStar.List.Tot.Base.length l) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (n = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(n = 0 = true) ==>
;         (forall (b: Prims.bool).
;             n = 0 == b ==>
;             n - 1 >= 0 /\
;             (forall (return_val: Prims.nat).
;                 return_val == n - 1 ==>
;                 Cons? l /\
;                 (forall (any_result: Prims.list t).
;                     l == any_result ==>
;                     (forall (any_result: Prims.list t).
;                         FStar.List.Tot.Base.tl l == any_result ==>
;                         (n - 1 << n \/ n - 1 === n /\ FStar.List.Tot.Base.tl l << l) /\
;                         (forall (return_val: l: Prims.list t {n - 1 << n \/ n - 1 === n /\ l << l}).
;                             return_val == FStar.List.Tot.Base.tl l ==>
;                             FStar.List.Tot.Base.tl l == return_val ==>
;                             FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) >= n - 1 /\
;                             (forall (pure_result: Prims.unit).
;                                 (let l1, l2 =
;                                     FStar.List.Tot.Base.splitAt (n - 1) (FStar.List.Tot.Base.tl l)
;                                   in
;                                   FStar.List.Tot.Base.length l1 == n - 1 /\
;                                   FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 ==
;                                   FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l)) ==>
;                                 k pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_splitAt_length’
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
   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
       (>=
        (BoxInt_proj_0
         (FStar.List.Tot.Base.length
          uu___1450
          x_1378c1a5fa8087df888d6af4fdbb3c14_1
          x_f281393b694dd05f714a3094f74a6da4_3))
        (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           (let
             ((@lb2
               (FStar.List.Tot.Base.splitAt
                uu___1450
                x_1378c1a5fa8087df888d6af4fdbb3c14_1
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_f281393b694dd05f714a3094f74a6da4_3)))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
            (and
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-154,27); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
             (or
              label_2
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-154,27); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
              (=
               (FStar.List.Tot.Base.length
                uu___1450
                x_1378c1a5fa8087df888d6af4fdbb3c14_1
                (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
               x_bb4e1c9af0265270f8e7a5f250f730e2_2))
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(155,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
             (or
              label_3
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(155,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
              (=
               (Prims.op_Addition
                (FStar.List.Tot.Base.length
                 uu___1450
                 x_1378c1a5fa8087df888d6af4fdbb3c14_1
                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
                (FStar.List.Tot.Base.length
                 uu___1450
                 x_1378c1a5fa8087df888d6af4fdbb3c14_1
                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
               (FStar.List.Tot.Base.length
                uu___1450
                x_1378c1a5fa8087df888d6af4fdbb3c14_1
                x_f281393b694dd05f714a3094f74a6da4_3))))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
         (and
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,5-158,10); use=Pulse.Lib.Sort.Merge.Spec.fst(158,5-158,10)
           (=
            (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
           (not
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,5-158,10); use=Pulse.Lib.Sort.Merge.Spec.fst(158,5-158,10)
            (=
             (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,5-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,5-158,67)
               (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0)) @x2))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
              (and
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(158,44-158,51)
               (or
                label_4
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(158,44-158,51)
                (>=
                 (BoxInt_proj_0
                  (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                 (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.nat)
                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                   (= @x3 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                  (and
                   ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=Pulse.Lib.Sort.Merge.Spec.fst(158,65-158,66)
                   (or
                    label_5
                    ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=Pulse.Lib.Sort.Merge.Spec.fst(158,65-158,66)
                    (BoxBool_proj_0
                     (Prims.uu___is_Cons
                      uu___1450
                      x_1378c1a5fa8087df888d6af4fdbb3c14_1
                      x_f281393b694dd05f714a3094f74a6da4_3)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___1450 x_1378c1a5fa8087df888d6af4fdbb3c14_1))
                       ;; def=FStar.List.Tot.Base.fst(52,8-52,9); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                       (= x_f281393b694dd05f714a3094f74a6da4_3 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Prims.list uu___1450 x_1378c1a5fa8087df888d6af4fdbb3c14_1))
                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                          (=
                           (FStar.List.Tot.Base.tl
                            uu___1450
                            x_1378c1a5fa8087df888d6af4fdbb3c14_1
                            x_f281393b694dd05f714a3094f74a6da4_3)
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                         (and
                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                          (or
                           label_6
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                           (Valid
                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                            (Prims.precedes
                             U_zero
                             U_zero
                             Prims.nat
                             Prims.nat
                             (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                             x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                           (and
                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-148,4); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                            (Valid
                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(148,3-148,4); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                             (Prims.op_Equals_Equals_Equals
                              U_zero
                              Prims.nat
                              Prims.nat
                              (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))
                              x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                            (Valid
                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,52-158,67)
                             (Prims.precedes
                              uu___1450
                              uu___1450
                              (Prims.list uu___1450 x_1378c1a5fa8087df888d6af4fdbb3c14_1)
                              (Prims.list uu___1450 x_1378c1a5fa8087df888d6af4fdbb3c14_1)
                              (FStar.List.Tot.Base.tl
                               uu___1450
                               x_1378c1a5fa8087df888d6af4fdbb3c14_1
                               x_f281393b694dd05f714a3094f74a6da4_3)
                              x_f281393b694dd05f714a3094f74a6da4_3))))
                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 (Tm_refine_651e806e93329082b0f6812e21a1ce33 uu___1450))
                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                              (=
                               @x6
                               (FStar.List.Tot.Base.tl
                                uu___1450
                                x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                x_f281393b694dd05f714a3094f74a6da4_3))
                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(149,3-158,67); use=Pulse.Lib.Sort.Merge.Spec.fst(158,2-158,67)
                              (=
                               (FStar.List.Tot.Base.tl
                                uu___1450
                                x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                x_f281393b694dd05f714a3094f74a6da4_3)
                               @x6))
                             ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                             (and
                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                              (or
                               label_7
                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                               (>=
                                (BoxInt_proj_0
                                 (FStar.List.Tot.Base.length
                                  uu___1450
                                  x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                  (FStar.List.Tot.Base.tl
                                   uu___1450
                                   x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                   x_f281393b694dd05f714a3094f74a6da4_3)))
                                (BoxInt_proj_0
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                  (BoxInt 1)))))
                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 Prims.unit)
                                  (let
                                    ((@lb8
                                      (FStar.List.Tot.Base.splitAt
                                       uu___1450
                                       x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                        (BoxInt 1))
                                       (FStar.List.Tot.Base.tl
                                        uu___1450
                                        x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                        x_f281393b694dd05f714a3094f74a6da4_3))))
                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                                   (and
                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-154,27); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                                    (=
                                     (FStar.List.Tot.Base.length
                                      uu___1450
                                      x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                      (FStar.Pervasives.Native.Mktuple2_@_1 @lb8))
                                     (Prims.op_Subtraction
                                      x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                      (BoxInt 1)))
                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(155,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                                    (=
                                     (Prims.op_Addition
                                      (FStar.List.Tot.Base.length
                                       uu___1450
                                       x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb8))
                                      (FStar.List.Tot.Base.length
                                       uu___1450
                                       x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
                                     (FStar.List.Tot.Base.length
                                      uu___1450
                                      x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                      (FStar.List.Tot.Base.tl
                                       uu___1450
                                       x_1378c1a5fa8087df888d6af4fdbb3c14_1
                                       x_f281393b694dd05f714a3094f74a6da4_3))))))
                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(158,24-158,43)
                                  (ApplyTT @x1 @x7)))
                                :qid @query.10))))
                            :qid @query.9))))
                        :qid @query.8)))
                     :qid @query.7))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.list_splitAt_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.Sort.Merge.Spec.list_splitAt_length
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.list_splitAt_length; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Prims.list @u0 @x1))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36); use=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36)
      (>=
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x3))
       (BoxInt_proj_0 @x2)))
     (let ((@lb4 (FStar.List.Tot.Base.splitAt.fuel_instrumented ZFuel @u0 @x1 @x2 @x3)))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(154,4-155,64)
      (and
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-154,27); use=Pulse.Lib.Sort.Merge.Spec.fst(154,4-154,27)
       (=
        (FStar.List.Tot.Base.length.fuel_instrumented
         ZFuel
         @u0
         @x1
         (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
        @x2)
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(155,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(155,4-155,64)
       (=
        (Prims.op_Addition
         (FStar.List.Tot.Base.length.fuel_instrumented
          ZFuel
          @u0
          @x1
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (FStar.List.Tot.Base.length.fuel_instrumented
          ZFuel
          @u0
          @x1
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
        (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x3)))))
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented ZFuel @u0 @x1 @x2 @x3))
    :qid lemma_Pulse.Lib.Sort.Merge.Spec.list_splitAt_length))
  :named lemma_Pulse.Lib.Sort.Merge.Spec.list_splitAt_length))
(push) ;; push{1
; universe local constant
(declare-fun uu___1007 () Universe)
; t : Type (Type)
(declare-fun x_57aa79031dc1d36641ef30816389359c_1 () Term)
; binder_x_57aa79031dc1d36641ef30816389359c_1
;;; Fact-ids: 
(assert
 (! (HasType x_57aa79031dc1d36641ef30816389359c_1 (Tm_type uu___1007))
  :named binder_x_57aa79031dc1d36641ef30816389359c_1))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; l : Prims.list t (Prims.list t)
(declare-fun x_2a201fd506672346b0cfcfbae56dae71_3 () Term)
; binder_x_2a201fd506672346b0cfcfbae56dae71_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_2a201fd506672346b0cfcfbae56dae71_3
   (Prims.list uu___1007 x_57aa79031dc1d36641ef30816389359c_1))
  :named binder_x_2a201fd506672346b0cfcfbae56dae71_3))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_splitAt_append (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Sort.Merge.Spec.list_splitAt_append@tok (Universe) Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (let l1, l2 = FStar.List.Tot.Base.splitAt n l in
;         l == l1 @ l2) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: t) (b: Prims.list t).
;             l == b :: b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                 (n = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;                 (~(n = 0 = true) ==>
;                   (forall (b: Prims.bool).
;                       n = 0 == b ==>
;                       n - 1 >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == n - 1 ==>
;                           (n - 1 << n \/ n - 1 === n /\ b << l) /\
;                           (forall (any_result: Prims.list t).
;                               b == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   (let l1, l2 = FStar.List.Tot.Base.splitAt (n - 1) b in
;                                     b == l1 @ l2) ==>
;                                   k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_splitAt_append’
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
   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           (let
             ((@lb2
               (FStar.List.Tot.Base.splitAt
                uu___1007
                x_57aa79031dc1d36641ef30816389359c_1
                x_bb4e1c9af0265270f8e7a5f250f730e2_2
                x_2a201fd506672346b0cfcfbae56dae71_3)))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(166,4-166,32); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
            (or
             label_2
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(166,4-166,32); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
             (=
              x_2a201fd506672346b0cfcfbae56dae71_3
              (FStar.List.Tot.Base.append
               uu___1007
               x_57aa79031dc1d36641ef30816389359c_1
               (FStar.Pervasives.Native.Mktuple2_@_1 @lb2)
               (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
         (and
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-163,4); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-169,9)
           (and
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-163,4); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-169,9)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-163,4); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-169,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___1007
               x_57aa79031dc1d36641ef30816389359c_1
               x_2a201fd506672346b0cfcfbae56dae71_3)))
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-163,4); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-169,9)
            (not
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-163,4); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-169,9)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___1007
               x_57aa79031dc1d36641ef30816389359c_1
               x_2a201fd506672346b0cfcfbae56dae71_3))))
           label_3)
          (implies
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-170,6); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-170,6)
           (=
            x_2a201fd506672346b0cfcfbae56dae71_3
            (Prims.Nil uu___1007 x_57aa79031dc1d36641ef30816389359c_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
           (not
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-163,4); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-169,9)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___1007
              x_57aa79031dc1d36641ef30816389359c_1
              x_2a201fd506672346b0cfcfbae56dae71_3)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_57aa79031dc1d36641ef30816389359c_1)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___1007 x_57aa79031dc1d36641ef30816389359c_1))
                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-171,10); use=Pulse.Lib.Sort.Merge.Spec.fst(169,8-171,10)
                  (=
                   x_2a201fd506672346b0cfcfbae56dae71_3
                   (Prims.Cons uu___1007 x_57aa79031dc1d36641ef30816389359c_1 @x2 @x3)))
                 ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                     (forall ((@x5 Term))
                      (! (implies
                        ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                        (Valid
                         ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                         (ApplyTT @x1 @x5))
                        ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                         (ApplyTT @x4 @x5)))
                       :weight 0
                       :pattern ((ApplyTT @x4 @x5))
                       :qid @query.8)))
                    ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                    (and
                     (implies
                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(172,7-172,12); use=Pulse.Lib.Sort.Merge.Spec.fst(172,7-172,12)
                      (=
                       (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
                       (BoxBool true))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType @x5 Prims.unit)
                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                          (ApplyTT @x4 @x5)))
                        :qid @query.9)))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                      (not
                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(172,7-172,12); use=Pulse.Lib.Sort.Merge.Spec.fst(172,7-172,12)
                       (=
                        (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 0))
                        (BoxBool true)))
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.bool)
                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(172,7-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,7-172,55)
                          (=
                           (Prims.op_Equality
                            Prims.int
                            x_bb4e1c9af0265270f8e7a5f250f730e2_2
                            (BoxInt 0))
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(172,46-172,53)
                          (or
                           label_4
                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(172,46-172,53)
                           (>=
                            (BoxInt_proj_0
                             (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1)))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                              (=
                               @x6
                               (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_2 (BoxInt 1))))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                             (and
                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(162,3-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                              (or
                               label_5
                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                               (Valid
                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 Prims.nat
                                 Prims.nat
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                  (BoxInt 1))
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(162,3-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                               (and
                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(162,3-162,4); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                                (Valid
                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(162,3-162,4); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                                 (Prims.op_Equals_Equals_Equals
                                  U_zero
                                  Prims.nat
                                  Prims.nat
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                   (BoxInt 1))
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                                (Valid
                                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55); use=Pulse.Lib.Sort.Merge.Spec.fst(172,54-172,55)
                                 (Prims.precedes
                                  uu___1007
                                  uu___1007
                                  (Prims.list uu___1007 x_57aa79031dc1d36641ef30816389359c_1)
                                  (Prims.list uu___1007 x_57aa79031dc1d36641ef30816389359c_1)
                                  @x3
                                  x_2a201fd506672346b0cfcfbae56dae71_3))))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (Prims.list uu___1007 x_57aa79031dc1d36641ef30816389359c_1))
                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(163,3-171,10); use=Pulse.Lib.Sort.Merge.Spec.fst(169,2-172,55)
                                  (= @x3 @x7))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(172,26-172,45)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     (let
                                       ((@lb9
                                         (FStar.List.Tot.Base.splitAt
                                          uu___1007
                                          x_57aa79031dc1d36641ef30816389359c_1
                                          (Prims.op_Subtraction
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                                           (BoxInt 1))
                                          @x3)))
                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(166,4-166,32); use=Pulse.Lib.Sort.Merge.Spec.fst(172,26-172,45)
                                      (=
                                       @x3
                                       (FStar.List.Tot.Base.append
                                        uu___1007
                                        x_57aa79031dc1d36641ef30816389359c_1
                                        (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
                                        (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)))))
                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(172,26-172,45)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(172,26-172,45)
                                     (ApplyTT @x4 @x8)))
                                   :qid @query.13)))
                                :qid @query.12))))
                            :qid @query.11))))
                        :qid @query.10)))))
                   :qid @query.7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.list_splitAt_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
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
; Lemma: Pulse.Lib.Sort.Merge.Spec.list_splitAt_append
;;; Fact-ids: Name Pulse.Lib.Sort.Merge.Spec.list_splitAt_append; Namespace Pulse.Lib.Sort.Merge.Spec
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 (Prims.list @u0 @x1)))
     (let ((@lb4 (FStar.List.Tot.Base.splitAt.fuel_instrumented ZFuel @u0 @x1 @x2 @x3)))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(166,4-166,32); use=Pulse.Lib.Sort.Merge.Spec.fst(166,4-166,32)
      (=
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented
        ZFuel
        @u0
        @x1
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented ZFuel @u0 @x1 @x2 @x3))
    :qid lemma_Pulse.Lib.Sort.Merge.Spec.list_splitAt_append))
  :named lemma_Pulse.Lib.Sort.Merge.Spec.list_splitAt_append))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
; universe local constant
(declare-fun uu___1076 () Universe)
; t : Type (Type)
(declare-fun x_1afc07f21c03dbc742f7ba192a97a666_1 () Term)
; binder_x_1afc07f21c03dbc742f7ba192a97a666_1
;;; Fact-ids: 
(assert
 (! (HasType x_1afc07f21c03dbc742f7ba192a97a666_1 (Tm_type uu___1076))
  :named binder_x_1afc07f21c03dbc742f7ba192a97a666_1))
; compare : _: t -> _: t -> Prims.int (_: t -> _: t -> Prims.int)
(declare-fun x_1ba9cd20e5d804f908784992a25ef576_2 () Term)
; _: t -> _: t -> int
(declare-fun Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b (Universe) Term)
; kinding_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-177,25); use=Pulse.Lib.Sort.Merge.Spec.fst(177,12-177,25)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b))
  :named kinding_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-177,25); use=Pulse.Lib.Sort.Merge.Spec.fst(177,12-177,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b))
; interpretation_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-177,25); use=Pulse.Lib.Sort.Merge.Spec.fst(177,12-177,25)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-177,25); use=Pulse.Lib.Sort.Merge.Spec.fst(177,12-177,25)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_1afc07f21c03dbc742f7ba192a97a666_1)
          (HasType @x3 x_1afc07f21c03dbc742f7ba192a97a666_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-177,25); use=Pulse.Lib.Sort.Merge.Spec.fst(177,12-177,25)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_1afc07f21c03dbc742f7ba192a97a666_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b))
; binder_x_1ba9cd20e5d804f908784992a25ef576_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_1ba9cd20e5d804f908784992a25ef576_2
   (Tm_arrow_e62cfb28edaa12d43b2c1d9f38799d6b uu___1076))
  :named binder_x_1ba9cd20e5d804f908784992a25ef576_2))
; l : Prims.list t (Prims.list t)
(declare-fun x_c52953088d607edb2f49bc5231d60632_3 () Term)
; binder_x_c52953088d607edb2f49bc5231d60632_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_c52953088d607edb2f49bc5231d60632_3
   (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1))
  :named binder_x_c52953088d607edb2f49bc5231d60632_3))

(declare-fun Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(178,3-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(178,3-195,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_dfa1a15ecd243f69056f609a2a52fd90))
  :named refinement_kinding_Tm_refine_dfa1a15ecd243f69056f609a2a52fd90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(178,3-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(178,3-195,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
      (Valid
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.List.Tot.Base.length @u2 @x3 @x1)
        (FStar.List.Tot.Base.length
         @u2
         x_1afc07f21c03dbc742f7ba192a97a666_1
         x_c52953088d607edb2f49bc5231d60632_3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_dfa1a15ecd243f69056f609a2a52fd90))
  :named refinement_interpretation_Tm_refine_dfa1a15ecd243f69056f609a2a52fd90))
; haseq for Tm_refine_dfa1a15ecd243f69056f609a2a52fd90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(178,3-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(178,3-195,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u0 @x1))))
    :qid haseqTm_refine_dfa1a15ecd243f69056f609a2a52fd90))
  :named haseqTm_refine_dfa1a15ecd243f69056f609a2a52fd90))
(declare-fun Pulse.Lib.Sort.Merge.Spec.spec_sort (Universe Term Term Term) Term)


; compare: (_: t -> _: t -> int) -> l: list t {List.Tot.Base.length l << List.Tot.Base.length l}   -> Tot (bool & list t)
(declare-fun Tm_arrow_555c7acaa462f56b23daaed92165dc6d (Universe) Term)
; kinding_Tm_arrow_555c7acaa462f56b23daaed92165dc6d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(176,7-195,40)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_555c7acaa462f56b23daaed92165dc6d))
  :named kinding_Tm_arrow_555c7acaa462f56b23daaed92165dc6d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(176,7-195,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u2)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_555c7acaa462f56b23daaed92165dc6d))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_555c7acaa462f56b23daaed92165dc6d))
; interpretation_Tm_arrow_555c7acaa462f56b23daaed92165dc6d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(176,7-195,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u1))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(176,7-195,40)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1))
          (HasType @x4 (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.Pervasives.Native.tuple2 U_zero @u1 Prims.bool (Prims.list @u1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_555c7acaa462f56b23daaed92165dc6d.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(176,7-195,40)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_555c7acaa462f56b23daaed92165dc6d.2))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(176,4-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(176,7-195,40)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_555c7acaa462f56b23daaed92165dc6d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u1)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_555c7acaa462f56b23daaed92165dc6d))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_555c7acaa462f56b23daaed92165dc6d))
(declare-fun Pulse.Lib.Sort.Merge.Spec.spec_sort@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17); use=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17); use=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Sort.Merge.Spec.spec_sort@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Sort.Merge.Spec.spec_sort @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Sort.Merge.Spec.spec_sort@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_sort @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_sort.1))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_sort@tok @u0))
    :qid token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_sort))
  :named token_correspondence_Pulse.Lib.Sort.Merge.Spec.spec_sort))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17); use=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Sort.Merge.Spec.spec_sort@tok @u0)
     (Tm_arrow_555c7acaa462f56b23daaed92165dc6d @u0))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_sort@tok @u0))
    :qid function_token_typing_Pulse.Lib.Sort.Merge.Spec.spec_sort))
  :named function_token_typing_Pulse.Lib.Sort.Merge.Spec.spec_sort))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17); use=Pulse.Lib.Sort.Merge.Spec.fst(175,8-175,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u0))
      (HasType @x3 (Tm_refine_dfa1a15ecd243f69056f609a2a52fd90 @u0 @x1)))
     (HasType
      (Pulse.Lib.Sort.Merge.Spec.spec_sort @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 U_zero @u0 Prims.bool (Prims.list @u0 @x1))))
    :pattern ((Pulse.Lib.Sort.Merge.Spec.spec_sort @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Sort.Merge.Spec.spec_sort))
  :named typing_Pulse.Lib.Sort.Merge.Spec.spec_sort))
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (b: Prims.nat).
;   FStar.List.Tot.Base.length l == b ==>
;   (forall (k: Prims.pure_post (Prims.bool & Prims.list t)).
;       (forall (x: Prims.bool & Prims.list t). {:pattern Prims.guard_free (k x)} k x) ==>
;       ~(b < 2 = true) ==>
;       (forall (b: Prims.bool).
;           b < 2 == b ==>
;           b / 2 >= 0 /\
;           (forall (return_val: Prims.nat).
;               return_val == b / 2 ==>
;               (forall (any_result: Prims.list t & Prims.list t).
;                   FStar.List.Tot.Base.splitAt (b / 2) l == any_result ==>
;                   (forall (b: Prims.list t) (b: Prims.list t).
;                       any_result == (b, b) ==>
;                       b / 2 >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == b / 2 ==>
;                           FStar.List.Tot.Base.length l >= b / 2 /\
;                           (forall (pure_result: Prims.unit).
;                               (let l1, l2 = FStar.List.Tot.Base.splitAt (b / 2) l in
;                                 FStar.List.Tot.Base.length l1 == b / 2 /\
;                                 FStar.List.Tot.Base.length l1 + FStar.List.Tot.Base.length l2 ==
;                                 FStar.List.Tot.Base.length l) ==>
;                               FStar.List.Tot.Base.length b == b / 2 /\
;                               (forall (pure_result: Prims.unit).
;                                   FStar.List.Tot.Base.length b == b / 2 ==>
;                                   FStar.List.Tot.Base.length b << FStar.List.Tot.Base.length l /\
;                                   (forall (any_result: Prims.list t).
;                                       b == any_result ==>
;                                       (forall (any_result: Prims.bool & Prims.list t).
;                                           Pulse.Lib.Sort.Merge.Spec.spec_sort compare b ==
;                                           any_result ==>
;                                           (forall (b: Prims.bool) (b: Prims.list t).
;                                               any_result == (b, b) ==>
;                                               (forall (k:
;                                                   Prims.pure_post (Prims.bool & Prims.list t)).
;                                                   (forall (x: Prims.bool & Prims.list t).
;                                                       {:pattern Prims.guard_free (k x)}
;                                                       k x) ==>
;                                                   ~(Prims.op_Negation b = true) ==>
;                                                   (forall (b: Prims.bool).
;                                                       Prims.op_Negation b == b ==>
;                                                       FStar.List.Tot.Base.length b <<
;                                                       FStar.List.Tot.Base.length l)))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec spec_sort’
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
   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,6-181,29); use=Pulse.Lib.Sort.Merge.Spec.fst(181,6-181,29)
       (=
        (FStar.List.Tot.Base.length
         uu___1076
         x_1afc07f21c03dbc742f7ba192a97a666_1
         x_c52953088d607edb2f49bc5231d60632_3)
        @x0))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType
           @x1
           (Prims.pure_post
            uu___1076
            (FStar.Pervasives.Native.tuple2
             U_zero
             uu___1076
             Prims.bool
             (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1))))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
          (not
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(182,5-182,12); use=Pulse.Lib.Sort.Merge.Spec.fst(182,5-182,12)
           (= (Prims.op_LessThan @x0 (BoxInt 2)) (BoxBool true))))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.bool)
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(182,5-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(182,5-195,40)
             (= (Prims.op_LessThan @x0 (BoxInt 2)) @x2))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
            (and
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(185,36-185,45)
             (or
              label_1
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(185,36-185,45)
              (>= (BoxInt_proj_0 (Prims.op_Division @x0 (BoxInt 2))) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                 (= @x3 (Prims.op_Division @x0 (BoxInt 2))))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType
                     @x4
                     (FStar.Pervasives.Native.tuple2
                      uu___1076
                      uu___1076
                      (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1)
                      (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1)))
                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(185,9-185,47); use=Pulse.Lib.Sort.Merge.Spec.fst(185,9-185,47)
                    (=
                     (FStar.List.Tot.Base.splitAt
                      uu___1076
                      x_1afc07f21c03dbc742f7ba192a97a666_1
                      (Prims.op_Division @x0 (BoxInt 2))
                      x_c52953088d607edb2f49bc5231d60632_3)
                     @x4))
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType @x5 (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1))
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1))
                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(185,9-185,15); use=Pulse.Lib.Sort.Merge.Spec.fst(185,9-185,15)
                          (=
                           @x4
                           (FStar.Pervasives.Native.Mktuple2
                            uu___1076
                            uu___1076
                            (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1)
                            (Prims.list uu___1076 x_1afc07f21c03dbc742f7ba192a97a666_1)
                            @x5
                            @x6)))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(186,32-186,41)
                          (or
                           label_2
                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Sort.Merge.Spec.fst(186,32-186,41)
                           (>=
                            (BoxInt_proj_0 (Prims.op_Division @x0 (BoxInt 2)))
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType @x7 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                              (= @x7 (Prims.op_Division @x0 (BoxInt 2))))
                             ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                             (and
                              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                              (or
                               label_3
                               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(151,12-151,36); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                               (>=
                                (BoxInt_proj_0
                                 (FStar.List.Tot.Base.length
                                  uu___1076
                                  x_1afc07f21c03dbc742f7ba192a97a666_1
                                  x_c52953088d607edb2f49bc5231d60632_3))
                                (BoxInt_proj_0 (Prims.op_Division @x0 (BoxInt 2)))))
                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x8 Prims.unit)
                                  (let
                                    ((@lb9
                                      (FStar.List.Tot.Base.splitAt
                                       uu___1076
                                       x_1afc07f21c03dbc742f7ba192a97a666_1
                                       (Prims.op_Division @x0 (BoxInt 2))
                                       x_c52953088d607edb2f49bc5231d60632_3)))
                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                                   (and
                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(154,4-154,27); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                                    (=
                                     (FStar.List.Tot.Base.length
                                      uu___1076
                                      x_1afc07f21c03dbc742f7ba192a97a666_1
                                      (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                     (Prims.op_Division @x0 (BoxInt 2)))
                                    ;; def=Pulse.Lib.Sort.Merge.Spec.fst(155,4-155,64); use=Pulse.Lib.Sort.Merge.Spec.fst(186,12-186,31)
                                    (=
                                     (Prims.op_Addition
                                      (FStar.List.Tot.Base.length
                                       uu___1076
                                       x_1afc07f21c03dbc742f7ba192a97a666_1
                                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                      (FStar.List.Tot.Base.length
                                       uu___1076
                                       x_1afc07f21c03dbc742f7ba192a97a666_1
                                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)))
                                     (FStar.List.Tot.Base.length
                                      uu___1076
                                      x_1afc07f21c03dbc742f7ba192a97a666_1
                                      x_c52953088d607edb2f49bc5231d60632_3)))))
                                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(187,12-187,18)
                                 (and
                                  ;; def=Pulse.Lib.Sort.Merge.Spec.fst(187,19-187,50); use=Pulse.Lib.Sort.Merge.Spec.fst(187,12-187,18)
                                  (or
                                   label_4
                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(187,19-187,50); use=Pulse.Lib.Sort.Merge.Spec.fst(187,12-187,18)
                                   (=
                                    (FStar.List.Tot.Base.length
                                     uu___1076
                                     x_1afc07f21c03dbc742f7ba192a97a666_1
                                     @x5)
                                    (Prims.op_Division @x0 (BoxInt 2))))
                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(187,12-187,18)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 Prims.unit)
                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(187,19-187,50); use=Pulse.Lib.Sort.Merge.Spec.fst(187,12-187,18)
                                      (=
                                       (FStar.List.Tot.Base.length
                                        uu___1076
                                        x_1afc07f21c03dbc742f7ba192a97a666_1
                                        @x5)
                                       (Prims.op_Division @x0 (BoxInt 2))))
                                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                     (and
                                      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(188,39-188,41)
                                      (or
                                       label_5
                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(188,39-188,41)
                                       (Valid
                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(188,39-188,41)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         Prims.nat
                                         Prims.nat
                                         (FStar.List.Tot.Base.length
                                          uu___1076
                                          x_1afc07f21c03dbc742f7ba192a97a666_1
                                          @x5)
                                         (FStar.List.Tot.Base.length
                                          uu___1076
                                          x_1afc07f21c03dbc742f7ba192a97a666_1
                                          x_c52953088d607edb2f49bc5231d60632_3))))
                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x10
                                           (Prims.list
                                            uu___1076
                                            x_1afc07f21c03dbc742f7ba192a97a666_1))
                                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(178,3-185,11); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                          (= @x5 @x10))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x11
                                              (FStar.Pervasives.Native.tuple2
                                               U_zero
                                               uu___1076
                                               Prims.bool
                                               (Prims.list
                                                uu___1076
                                                x_1afc07f21c03dbc742f7ba192a97a666_1)))
                                             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(188,9-188,41); use=Pulse.Lib.Sort.Merge.Spec.fst(188,9-188,41)
                                             (=
                                              (Pulse.Lib.Sort.Merge.Spec.spec_sort
                                               uu___1076
                                               x_1afc07f21c03dbc742f7ba192a97a666_1
                                               x_1ba9cd20e5d804f908784992a25ef576_2
                                               @x5)
                                              @x11))
                                            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (HasType @x12 Prims.bool)
                                               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x13
                                                    (Prims.list
                                                     uu___1076
                                                     x_1afc07f21c03dbc742f7ba192a97a666_1))
                                                   ;; def=Pulse.Lib.Sort.Merge.Spec.fst(188,9-188,17); use=Pulse.Lib.Sort.Merge.Spec.fst(188,9-188,17)
                                                   (=
                                                    @x11
                                                    (FStar.Pervasives.Native.Mktuple2
                                                     U_zero
                                                     uu___1076
                                                     Prims.bool
                                                     (Prims.list
                                                      uu___1076
                                                      x_1afc07f21c03dbc742f7ba192a97a666_1)
                                                     @x12
                                                     @x13)))
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x14
                                                       (Prims.pure_post
                                                        uu___1076
                                                        (FStar.Pervasives.Native.tuple2
                                                         U_zero
                                                         uu___1076
                                                         Prims.bool
                                                         (Prims.list
                                                          uu___1076
                                                          x_1afc07f21c03dbc742f7ba192a97a666_1))))
                                                      ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                                      (forall ((@x15 Term))
                                                       (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                                        (Valid
                                                         ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                                         (ApplyTT @x14 @x15))
                                                        :pattern ((ApplyTT @x14 @x15))
                                                        :qid @query.16))
                                                      ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                                      (not
                                                       ;; def=Pulse.Lib.Sort.Merge.Spec.fst(189,7-189,14); use=Pulse.Lib.Sort.Merge.Spec.fst(189,7-189,14)
                                                       (= (Prims.op_Negation @x12) (BoxBool true))))
                                                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x15 Prims.bool)
                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(189,7-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(189,7-195,40)
                                                         (= (Prims.op_Negation @x12) @x15))
                                                        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(192,41-192,43)
                                                        (or
                                                         label_6
                                                         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(192,41-192,43)
                                                         (Valid
                                                          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(181,1-195,40); use=Pulse.Lib.Sort.Merge.Spec.fst(192,41-192,43)
                                                          (Prims.precedes
                                                           U_zero
                                                           U_zero
                                                           Prims.nat
                                                           Prims.nat
                                                           (FStar.List.Tot.Base.length
                                                            uu___1076
                                                            x_1afc07f21c03dbc742f7ba192a97a666_1
                                                            @x6)
                                                           (FStar.List.Tot.Base.length
                                                            uu___1076
                                                            x_1afc07f21c03dbc742f7ba192a97a666_1
                                                            x_c52953088d607edb2f49bc5231d60632_3)))))
                                                       :qid @query.17)))
                                                    :qid @query.15)))
                                                 :qid @query.14)))
                                              :qid @query.13)))
                                           :qid @query.12)))
                                        :qid @query.11))))
                                    :qid @query.10))))
                                :qid @query.9))))
                            :qid @query.8))))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.spec_sort, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___280 () Universe)
; universe local constant
(declare-fun uu___281 () Universe)
; universe local constant
(declare-fun uu___282 () Universe)
; universe local constant
(declare-fun uu___283 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: t1 -> _: t2 -> _: t3 -> _: t4 -> prop
(declare-fun
 Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73
 (Term Term Term Term Universe Universe Universe Universe)
 Term)
; kinding_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73 @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max (U_max @u4 @u7) @u6) @u5)))
    :pattern
     ((HasType
       (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73 @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max (U_max @u4 @u7) @u6) @u5))))
    :qid kinding_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73))
  :named kinding_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73))
; interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2) (HasType @x11 @x3) (HasType @x12 @x4))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x12) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x12))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73.2))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73.3))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-199,34); use=Pulse.Lib.Sort.Merge.Spec.fst(199,6-199,34)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2) (HasType @x11 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73.4))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73))
(declare-fun Tm_refine_e323eb113542a499c8fb48a9fabb710b (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e323eb113542a499c8fb48a9fabb710b))
  :named refinement_kinding_Tm_refine_e323eb113542a499c8fb48a9fabb710b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-201,61)
       (and
        ;; def=Pulse.Lib.Sort.Merge.Spec.fst(202,14-202,27); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-201,61)
        (Valid
         ;; def=Pulse.Lib.Sort.Merge.Spec.fst(202,14-202,27); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-201,61)
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x2 @x3) @x4) @x5) @x6))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-201,61)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType @x8 Prims.unit)
            ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(203,13-203,14)
            (Valid
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(203,13-203,14)
             @x7))
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15)
           (not
            ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15)
            (= @x8 @x1)))
          :qid refinement_interpretation_Tm_refine_e323eb113542a499c8fb48a9fabb710b.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_e323eb113542a499c8fb48a9fabb710b))
  :named refinement_interpretation_Tm_refine_e323eb113542a499c8fb48a9fabb710b))
; haseq for Tm_refine_e323eb113542a499c8fb48a9fabb710b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-203,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_e323eb113542a499c8fb48a9fabb710b))
  :named haseqTm_refine_e323eb113542a499c8fb48a9fabb710b))
; x1: t1 -> x2: t2 -> x3: t3 -> x4: t4 -> Lemma (requires p x1 x2 x3 x4) (ensures q)
(declare-fun
 Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38
 (Term Term Term Term Term Term Universe Universe Universe Universe)
 Term)
; kinding_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (HasType
     (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38 @x0 @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)
     (Tm_type (U_max (U_max (U_max @u6 @u9) @u8) @u7)))
    :pattern
     ((HasType
       (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38 @x0 @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)
       (Tm_type (U_max (U_max (U_max @u6 @u9) @u8) @u7))))
    :qid kinding_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38))
  :named kinding_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe)
     (@u9 Universe)
     (@u10 Universe)
     (@u11 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38 @x2 @x3 @x4 @x5 @x6 @x7 @u8 @u9 @u10 @u11))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38 @x2 @x3 @x4 @x5 @x6 @x7 @u8 @u9 @u10 @u11)))
    :qid Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38))
  :named Pulse.Lib.Sort.Merge.Spec_pre_typing_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38))
; interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe)
     (@u10 Universe))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38 @x1 @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9 @u10))
     (and
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
      (forall ((@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-201,61)
          (Valid
           ;; def=Pulse.Lib.Sort.Merge.Spec.fst(202,14-202,27); use=Pulse.Lib.Sort.Merge.Spec.fst(201,56-201,61)
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x1 @x11) @x12) @x13) @x14))
          (HasType @x11 @x2)
          (HasType @x12 @x3)
          (HasType @x13 @x4)
          (HasType @x14 @x5))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13) @x14)
          (Tm_refine_e323eb113542a499c8fb48a9fabb710b @x1 @x11 @x12 @x13 @x14 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13) @x14))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
      (forall ((@x11 Term))
       (! (implies (HasType @x11 @x2) (IsTotFun (ApplyTT @x0 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38.2))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
      (forall ((@x11 Term) (@x12 Term))
       (! (implies
         (and (HasType @x11 @x2) (HasType @x12 @x3))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT @x0 @x11) @x12))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38.3))
      ;; def=Pulse.Lib.Sort.Merge.Spec.fst(198,4-203,15); use=Pulse.Lib.Sort.Merge.Spec.fst(201,13-203,15)
      (forall ((@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and (HasType @x11 @x2) (HasType @x12 @x3) (HasType @x13 @x4))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13))
        :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38.4))))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38 @x1 @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9 @u10)))
    :qid Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38))
  :named Pulse.Lib.Sort.Merge.Spec_interpretation_Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38))
; Encoding query formula : forall (t1: Type)
;   (t2: Type)
;   (t3: Type)
;   (t4: Type)
;   (p: (_: t1 -> _: t2 -> _: t3 -> _: t4 -> Prims.prop))
;   (q: Prims.prop)
;   (prf:
;   (x1: t1 -> x2: t2 -> x3: t3 -> x4: t4
;       -> FStar.Pervasives.Lemma (requires p x1 x2 x3 x4) (ensures q))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (exists (x1: t1) (x2: t2) (x3: t3) (x4: t4). p x1 x2 x3 x4) /\
;     (forall (pure_result: Prims.unit). q ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: t1) (y: t2) (z: t3) (w: t4). p x y z w ==> q) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists4_elim’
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
       (HasType @x0 (Tm_type uu___280))
       (HasType @x1 (Tm_type uu___281))
       (HasType @x2 (Tm_type uu___282))
       (HasType @x3 (Tm_type uu___283))
       (HasType
        @x4
        (Tm_arrow_5eedcdff0762bdaf1d0cc8cba3a94f73
         @x0
         @x1
         @x2
         @x3
         uu___280
         uu___281
         uu___282
         uu___283))
       (HasType @x5 Prims.prop)
       (HasType
        @x6
        (Tm_arrow_9a3e9a545ee6aac5e042953632b8cb38
         @x4
         @x0
         @x1
         @x2
         @x3
         @x5
         uu___280
         uu___281
         uu___282
         uu___283)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.Sort.Merge.Spec.fst(206,12-206,46); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
          (exists ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
           (! (and
             (HasType @x8 @x0)
             (HasType @x9 @x1)
             (HasType @x10 @x2)
             (HasType @x11 @x3)
             ;; def=Pulse.Lib.Sort.Merge.Spec.fst(206,33-206,46); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
             (Valid
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(206,33-206,46); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
              (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x4 @x8) @x9) @x10) @x11)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(207,11-207,12)
              (or
               label_2
               ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(207,11-207,12)
               (Valid
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(207,11-207,12)
                @x5)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
               (ApplyTT @x7 @x8)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
         (forall ((@x8 Term))
          (! (implies
            (and
             (HasType @x8 Prims.unit)
             ;; def=FStar.Classical.fsti(273,12-273,71); use=Pulse.Lib.Sort.Merge.Spec.fst(208,12-208,26)
             (forall ((@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
              (! (implies
                (and
                 (HasType @x9 @x0)
                 (HasType @x10 @x1)
                 (HasType @x11 @x2)
                 (HasType @x12 @x3)
                 ;; def=FStar.Classical.fsti(52,13-52,16); use=Pulse.Lib.Sort.Merge.Spec.fst(208,12-208,26)
                 (Valid
                  ;; def=FStar.Classical.fsti(52,13-52,16); use=Pulse.Lib.Sort.Merge.Spec.fst(208,12-208,26)
                  (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x4 @x9) @x10) @x11) @x12)))
                ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(203,13-203,14)
                (Valid
                 ;; def=Pulse.Lib.Sort.Merge.Spec.fst(200,3-200,4); use=Pulse.Lib.Sort.Merge.Spec.fst(203,13-203,14)
                 @x5))
               :qid @query.5)))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Spec.fst(208,2-208,89)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Spec.exists4_elim, 1)
; STATUS: unsat
