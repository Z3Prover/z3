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

(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Box.box (Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Deque.deque (Term) Term)
(declare-fun Pulse.Lib.DequeRef.dq (Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(31,4-31,7); use=Pulse.Lib.Box.fsti(31,4-31,7)
  (forall ((@x0 Term))
   (! (= 103 (Term_constr_id (Pulse.Lib.Box.box @x0)))
    :pattern ((Pulse.Lib.Box.box @x0))
    :qid constructor_distinct_Pulse.Lib.Box.box))
  :named constructor_distinct_Pulse.Lib.Box.box))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Deque.deque; Namespace Pulse.Lib.Deque
(assert
 (! ;; def=Pulse.Lib.Deque.fsti(8,4-8,9); use=Pulse.Lib.Deque.fsti(8,4-8,9)
  (forall ((@x0 Term))
   (! (= 103 (Term_constr_id (Pulse.Lib.Deque.deque @x0)))
    :pattern ((Pulse.Lib.Deque.deque @x0))
    :qid constructor_distinct_Pulse.Lib.Deque.deque))
  :named constructor_distinct_Pulse.Lib.Deque.deque))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
; Equation for Pulse.Lib.DequeRef.dq
;;; Fact-ids: Name Pulse.Lib.DequeRef.dq; Namespace Pulse.Lib.DequeRef
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(9,4-9,6); use=Pulse.Lib.DequeRef.fst(9,4-9,6)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.DequeRef.dq @x0) (Pulse.Lib.Box.box (Pulse.Lib.Deque.deque @x0)))
    :pattern ((Pulse.Lib.DequeRef.dq @x0))
    :qid equation_Pulse.Lib.DequeRef.dq))
  :named equation_Pulse.Lib.DequeRef.dq))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(31,4-31,7); use=Pulse.Lib.Box.fsti(31,4-31,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.Box.box @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Box.box @x0))
    :qid typing_Pulse.Lib.Box.box))
  :named typing_Pulse.Lib.Box.box))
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
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.rewrites_to_p))
  :named typing_Pulse.Lib.Core.rewrites_to_p))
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
;;; Fact-ids: Name Pulse.Lib.Deque.deque; Namespace Pulse.Lib.Deque
(assert
 (! ;; def=Pulse.Lib.Deque.fsti(8,4-8,9); use=Pulse.Lib.Deque.fsti(8,4-8,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.Deque.deque @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Deque.deque @x0))
    :qid typing_Pulse.Lib.Deque.deque))
  :named typing_Pulse.Lib.Deque.deque))
; free var typing
;;; Fact-ids: Name Pulse.Lib.DequeRef.dq; Namespace Pulse.Lib.DequeRef
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(9,4-9,6); use=Pulse.Lib.DequeRef.fst(9,4-9,6)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.DequeRef.dq @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.DequeRef.dq @x0))
    :qid typing_Pulse.Lib.DequeRef.dq))
  :named typing_Pulse.Lib.DequeRef.dq))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d98cfbba626a1465ec718eb7f733844c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
      (=
       (FStar.Pervasives.Native.snd U_zero U_zero (Pulse.Lib.Deque.deque @x2) @x2 @x3)
       (FStar.Ghost.reveal U_zero @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; haseq for Tm_refine_d98cfbba626a1465ec718eb7f733844c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2))))
    :qid haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
; Encoding query formula : forall (t: Type0) (l: Pulse.Lib.DequeRef.dq t) (x: FStar.Ghost.erased t)
;   (xs: FStar.Ghost.erased (Prims.list t)) (_xx5: FStar.Ghost.erased (Pulse.Lib.Deque.deque t))
;   (xx: Pulse.Lib.Deque.deque t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p xx _xx5))
;   (yy: Pulse.Lib.Deque.deque t & t) (__: Prims.squash (FStar.Pervasives.Native.snd yy == x))
;   (__: Prims.unit).
;   FStar.Pervasives.Native.snd yy == x
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(51,2-51,8): check_return
; @Pulse.Lib.DequeRef.fst(51,2-51,8): Tm_Return
; @Pulse.Lib.DequeRef.fst(50,2-50,12): check_assert
; @Pulse.Lib.DequeRef.fst(50,2-50,12): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(49,2-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(49,2-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(49,2-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(49,2-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(46,2-46,35): check_assert
; @Pulse.Lib.DequeRef.fst(46,2-46,35): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(45,2-45,14): check_assert
; @Pulse.Lib.DequeRef.fst(45,2-45,14): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(45,2-51,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_front] (...)’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Deque.deque @x0)))
       (HasType @x5 (Pulse.Lib.Deque.deque @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Deque.deque @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Deque.deque @x0) @x4))))
       (HasType @x7 (FStar.Pervasives.Native.tuple2 U_zero U_zero (Pulse.Lib.Deque.deque @x0) @x0))
       (HasType @x8 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x7 @x2))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.DequeRef.fst(39,31-51,8); use=Pulse.Lib.DequeRef.fst(39,31-51,8)
      (or
       label_1
       ;; def=Pulse.Lib.DequeRef.fst(39,31-51,8); use=Pulse.Lib.DequeRef.fst(39,31-51,8)
       (=
        (FStar.Pervasives.Native.snd U_zero U_zero (Pulse.Lib.Deque.deque @x0) @x0 @x7)
        (FStar.Ghost.reveal U_zero @x0 @x2))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_front, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d98cfbba626a1465ec718eb7f733844c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
      (=
       (FStar.Pervasives.Native.snd U_zero U_zero (Pulse.Lib.Deque.deque @x2) @x2 @x3)
       (FStar.Ghost.reveal U_zero @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; haseq for Tm_refine_d98cfbba626a1465ec718eb7f733844c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,31-40,28); use=Pulse.Lib.DequeRef.fst(39,31-40,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2))))
    :qid haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
(declare-fun Tm_refine_84c2f85aae2f0672583402b82dbc7d25 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,47-43,22); use=Pulse.Lib.DequeRef.fst(39,47-43,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,47-43,22); use=Pulse.Lib.DequeRef.fst(39,47-43,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(39,47-43,22); use=Pulse.Lib.DequeRef.fst(39,47-43,22)
      (= @x2 (FStar.Ghost.reveal U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; haseq for Tm_refine_84c2f85aae2f0672583402b82dbc7d25
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(39,47-43,22); use=Pulse.Lib.DequeRef.fst(39,47-43,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2))))
    :qid haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
; Encoding query formula : forall (t: Type0) (l: Pulse.Lib.DequeRef.dq t) (x: FStar.Ghost.erased t)
;   (xs: FStar.Ghost.erased (Prims.list t)) (_xx5: FStar.Ghost.erased (Pulse.Lib.Deque.deque t))
;   (xx: Pulse.Lib.Deque.deque t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p xx _xx5))
;   (yy: Pulse.Lib.Deque.deque t & t) (__: Prims.squash (FStar.Pervasives.Native.snd yy == x))
;   (__: Prims.unit) (__: t) (__: Prims.squash (__ == x)).
;   __ == x
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(51,2-51,8): check_return
; @Pulse.Lib.DequeRef.fst(51,2-51,8): Tm_Return
; @Pulse.Lib.DequeRef.fst(50,2-50,12): check_assert
; @Pulse.Lib.DequeRef.fst(50,2-50,12): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(49,2-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(49,2-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(49,2-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(49,2-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(47,14-51,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): check_bind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(46,36-51,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(46,2-46,35): check_assert
; @Pulse.Lib.DequeRef.fst(46,2-46,35): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(45,2-45,14): check_assert
; @Pulse.Lib.DequeRef.fst(45,2-45,14): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(45,2-51,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_front] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Deque.deque @x0)))
       (HasType @x5 (Pulse.Lib.Deque.deque @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Deque.deque @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Deque.deque @x0) @x4))))
       (HasType @x7 (FStar.Pervasives.Native.tuple2 U_zero U_zero (Pulse.Lib.Deque.deque @x0) @x0))
       (HasType @x8 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x7 @x2))
       (HasType @x9 Prims.unit)
       (HasType @x10 @x0)
       (HasType @x11 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x10 @x0 @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(39,47-43,22); use=Pulse.Lib.DequeRef.fst(39,47-43,22)
      (or
       label_1
       ;; def=Pulse.Lib.DequeRef.fst(39,47-43,22); use=Pulse.Lib.DequeRef.fst(39,47-43,22)
       (= @x10 (FStar.Ghost.reveal U_zero @x0 @x2))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_front, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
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
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fsti(24,57-24,65); use=Pulse.Lib.DequeRef.fsti(24,57-24,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
; Encoding query formula : forall (t: Type0)
;   (l: Pulse.Lib.DequeRef.dq t)
;   (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs})
;   (y: t).
;   Cons? xs
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fsti(24,0-27,32): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(26,29-26,31)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(26,29-26,31)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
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

; QUERY ID: (Pulse.Lib.DequeRef.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.__proj__Cons__item__hd (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__hd @u0 @x1 @x2) (Prims.Cons_@hd @x2))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@hd))
  :named proj_equation_Prims.Cons_@hd))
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
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__hd @u0 @x1 @x2) @x1))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__hd))
  :named typing_Prims.__proj__Cons__item__hd))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fsti(24,57-24,65); use=Pulse.Lib.DequeRef.fsti(24,57-24,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
(declare-fun Tm_refine_f258f988710195b7fd4f893bfb1a1812 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(26,14-26,42); use=Pulse.Lib.DequeRef.fsti(26,14-26,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named refinement_kinding_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(26,14-26,42); use=Pulse.Lib.DequeRef.fsti(26,14-26,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.Lib.DequeRef.fsti(26,35-26,37); use=Pulse.Lib.DequeRef.fsti(26,35-26,37)
      (=
       (Prims.__proj__Cons__item__hd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3))
       @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named refinement_interpretation_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
; haseq for Tm_refine_f258f988710195b7fd4f893bfb1a1812
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(26,14-26,42); use=Pulse.Lib.DequeRef.fsti(26,14-26,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1))))
    :qid haseqTm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named haseqTm_refine_f258f988710195b7fd4f893bfb1a1812))
; Encoding query formula : forall (t: Type0)
;   (l: Pulse.Lib.DequeRef.dq t)
;   (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs})
;   (__: y: t{xs.hd == y}).
;   Cons? xs
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fsti(27,11-27,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.DequeRef.fsti(24,0-27,32): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))
       (HasType @x3 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x2)))
      ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,26-27,28)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,26-27,28)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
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

; QUERY ID: (Pulse.Lib.DequeRef.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fsti(24,57-24,65); use=Pulse.Lib.DequeRef.fsti(24,57-24,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(24,32-24,68); use=Pulse.Lib.DequeRef.fsti(24,32-24,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
(declare-fun Tm_refine_f258f988710195b7fd4f893bfb1a1812 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(26,14-26,42); use=Pulse.Lib.DequeRef.fsti(26,14-26,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named refinement_kinding_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(26,14-26,42); use=Pulse.Lib.DequeRef.fsti(26,14-26,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.Lib.DequeRef.fsti(26,35-26,37); use=Pulse.Lib.DequeRef.fsti(26,35-26,37)
      (=
       (Prims.__proj__Cons__item__hd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3))
       @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named refinement_interpretation_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
; haseq for Tm_refine_f258f988710195b7fd4f893bfb1a1812
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fsti(26,14-26,42); use=Pulse.Lib.DequeRef.fsti(26,14-26,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1))))
    :qid haseqTm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named haseqTm_refine_f258f988710195b7fd4f893bfb1a1812))

; Encoding query formula : forall (t: Type0).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l: Pulse.Lib.DequeRef.dq t).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs}).
;       (forall (y: t) (any_result: Prims.list t). xs == any_result ==> Cons? xs) /\
;       (forall (any_result: Type0).
;           y: t{xs.hd == y} == any_result ==>
;           (forall (y: t) (any_result: Prims.list t). xs == any_result ==> Cons? xs) /\
;           (forall (x: y: t{xs.hd == y}).
;               (* - Could not prove post-condition *)
;               forall (any_result: Prims.list t). xs == any_result ==> Cons? xs))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.DequeRef.pop_alt’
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
   ;; def=Pulse.Lib.DequeRef.fsti(24,0-27,32); use=Pulse.Lib.DequeRef.fsti(24,0-27,32)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.DequeRef.fsti(24,15-27,16); use=Pulse.Lib.DequeRef.fsti(24,15-27,16)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
         ;; def=Pulse.Lib.DequeRef.fsti(24,26-27,16); use=Pulse.Lib.DequeRef.fsti(24,26-27,16)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.DequeRef.fsti(24,32-27,16)
            (and
             ;; def=Pulse.Lib.DequeRef.fsti(24,32-27,16); use=Pulse.Lib.DequeRef.fsti(24,32-27,16)
             (forall ((@x3 Term) (@x4 Term))
              (! (implies
                (and
                 (HasType @x3 @x0)
                 (HasType @x4 (Prims.list U_zero @x0))
                 ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(26,29-26,34)
                 (= (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2) @x4))
                ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(26,32-26,34)
                (or
                 label_1
                 ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(26,32-26,34)
                 (BoxBool_proj_0
                  (Prims.uu___is_Cons
                   U_zero
                   @x0
                   (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.DequeRef.fsti(24,32-27,16)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Tm_type U_zero))
                 ;; def=Pulse.Lib.Core.fsti(220,9-220,10); use=Pulse.Lib.DequeRef.fsti(24,32-27,16)
                 (= (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x2) @x3))
                ;; def=Pulse.Lib.DequeRef.fsti(24,32-27,16); use=Pulse.Lib.DequeRef.fsti(24,32-27,16)
                (and
                 ;; def=Pulse.Lib.DequeRef.fsti(27,11-27,16); use=Pulse.Lib.DequeRef.fsti(27,11-27,16)
                 (forall ((@x4 Term) (@x5 Term))
                  (! (implies
                    (and
                     (HasType @x4 @x0)
                     (HasType @x5 (Prims.list U_zero @x0))
                     ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,11-27,16)
                     (= (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2) @x5))
                    ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(26,32-26,34)
                    (or
                     label_2
                     ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,11-27,16)
                     (BoxBool_proj_0
                      (Prims.uu___is_Cons
                       U_zero
                       @x0
                       (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
                   :qid @query.5))
                 ;; def=Pulse.Lib.DequeRef.fsti(24,32-27,16); use=Pulse.Lib.DequeRef.fsti(24,32-27,16)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x2))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.DequeRef.fsti(27,11-27,16)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.list U_zero @x0))
                        ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,11-27,16)
                        (= (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2) @x5))
                       ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,29-27,31)
                       (or
                        label_3
                        ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fsti(27,11-27,16)
                        (BoxBool_proj_0
                         (Prims.uu___is_Cons
                          U_zero
                          @x0
                          (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
                      :qid @query.7)))
                   :qid @query.6))))
               :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.DequeRef.pop_alt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(54,57-54,65); use=Pulse.Lib.DequeRef.fst(54,57-54,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
; Encoding query formula : forall (t: Type0)
;   (l: Pulse.Lib.DequeRef.dq t)
;   (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs})
;   (y: t).
;   Cons? xs
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(58,1-60,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fst(56,29-56,31)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fst(56,29-56,31)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_alt, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(54,57-54,65); use=Pulse.Lib.DequeRef.fst(54,57-54,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
(declare-fun Tm_refine_f258f988710195b7fd4f893bfb1a1812 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(56,14-56,42); use=Pulse.Lib.DequeRef.fst(56,14-56,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named refinement_kinding_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(56,14-56,42); use=Pulse.Lib.DequeRef.fst(56,14-56,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.Lib.DequeRef.fst(56,35-56,37); use=Pulse.Lib.DequeRef.fst(56,35-56,37)
      (=
       (Prims.__proj__Cons__item__hd
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3))
       @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named refinement_interpretation_Tm_refine_f258f988710195b7fd4f893bfb1a1812))
; haseq for Tm_refine_f258f988710195b7fd4f893bfb1a1812
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(56,14-56,42); use=Pulse.Lib.DequeRef.fst(56,14-56,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x1))))
    :qid haseqTm_refine_f258f988710195b7fd4f893bfb1a1812))
  :named haseqTm_refine_f258f988710195b7fd4f893bfb1a1812))
; Encoding query formula : forall (t: Type0)
;   (l: Pulse.Lib.DequeRef.dq t)
;   (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs})
;   (__: y: t{xs.hd == y}).
;   Cons? xs
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(57,11-57,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.DequeRef.fst(58,1-60,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))
       (HasType @x3 (Tm_refine_f258f988710195b7fd4f893bfb1a1812 @x0 @x2)))
      ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fst(57,26-57,28)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fst(57,26-57,28)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_alt, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(54,57-54,65); use=Pulse.Lib.DequeRef.fst(54,57-54,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
; Encoding query formula : forall (t: Type0) (l: Pulse.Lib.DequeRef.dq t) (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs}).
;   Cons? xs
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(59,10-59,19): core_check_term_at_type
; @Pulse.Lib.DequeRef.fst(59,10-59,51): st
; @Pulse.Lib.DequeRef.fst(59,10-59,51): Tm_ST
; @Pulse.Lib.DequeRef.fst(58,1-60,3): check_bind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): Tm_Bind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): check_tot_bind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
      ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fst(59,30-59,32)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=Pulse.Lib.DequeRef.fst(59,30-59,32)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_alt, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(54,57-54,65); use=Pulse.Lib.DequeRef.fst(54,57-54,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
; Encoding query formula : forall (t: Type0) (l: Pulse.Lib.DequeRef.dq t) (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs}).
;   xs == xs.hd :: xs.tl
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
      ;; def=Pulse.Lib.DequeRef.fst(54,29-59,50); use=Pulse.Lib.DequeRef.fst(54,29-59,50)
      (or
       label_1
       ;; def=Pulse.Lib.DequeRef.fst(54,29-59,50); use=Pulse.Lib.DequeRef.fst(54,29-59,50)
       (=
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)
        (Prims.Cons
         U_zero
         @x0
         (Prims.__proj__Cons__item__hd
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2))
         (Prims.__proj__Cons__item__tl
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2))))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_alt, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0fd152b983a71a798202d1912fdd2c46 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_kinding_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (Prims.list U_zero @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(54,57-54,65); use=Pulse.Lib.DequeRef.fst(54,57-54,65)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x2)))
    :qid refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named refinement_interpretation_Tm_refine_0fd152b983a71a798202d1912fdd2c46))
; haseq for Tm_refine_0fd152b983a71a798202d1912fdd2c46
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,32-54,68); use=Pulse.Lib.DequeRef.fst(54,32-54,68)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))))
    :qid haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
  :named haseqTm_refine_0fd152b983a71a798202d1912fdd2c46))
(declare-fun Tm_refine_dbbf048ed054b2fa6c7e02271a24636a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,52-59,35); use=Pulse.Lib.DequeRef.fst(54,47-59,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dbbf048ed054b2fa6c7e02271a24636a))
  :named refinement_kinding_Tm_refine_dbbf048ed054b2fa6c7e02271a24636a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,52-59,35); use=Pulse.Lib.DequeRef.fst(54,47-59,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(54,52-59,35); use=Pulse.Lib.DequeRef.fst(54,47-59,35)
      (=
       @x2
       (Prims.__proj__Cons__item__hd
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbbf048ed054b2fa6c7e02271a24636a))
  :named refinement_interpretation_Tm_refine_dbbf048ed054b2fa6c7e02271a24636a))
; haseq for Tm_refine_dbbf048ed054b2fa6c7e02271a24636a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(54,52-59,35); use=Pulse.Lib.DequeRef.fst(54,47-59,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x0 @x1 @x2))))
    :qid haseqTm_refine_dbbf048ed054b2fa6c7e02271a24636a))
  :named haseqTm_refine_dbbf048ed054b2fa6c7e02271a24636a))
; Encoding query formula : forall (t: Type0)
;   (l: Pulse.Lib.DequeRef.dq t)
;   (xs: FStar.Ghost.erased (Prims.list t) {Cons? xs})
;   (y: t)
;   (__: Prims.squash (y == xs.hd)).
;   xs.hd == y
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(60,2-60,3): check_term_with_expected_type
; @Pulse.Lib.DequeRef.fst(60,2-60,3): check_return
; @Pulse.Lib.DequeRef.fst(60,2-60,3): Tm_Return
; @Pulse.Lib.DequeRef.fst(58,1-60,3): check_bind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): Tm_Bind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): check_tot_bind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(58,1-60,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_alt] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (Tm_refine_0fd152b983a71a798202d1912fdd2c46 @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_dbbf048ed054b2fa6c7e02271a24636a @x3 @x0 @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(56,35-56,37); use=Pulse.Lib.DequeRef.fst(56,35-56,37)
      (or
       label_1
       ;; def=Pulse.Lib.DequeRef.fst(56,35-56,37); use=Pulse.Lib.DequeRef.fst(56,35-56,37)
       (=
        (Prims.__proj__Cons__item__hd
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2))
        @x3)))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_alt, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d98cfbba626a1465ec718eb7f733844c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
      (=
       (FStar.Pervasives.Native.snd U_zero U_zero (Pulse.Lib.Deque.deque @x2) @x2 @x3)
       (FStar.Ghost.reveal U_zero @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; haseq for Tm_refine_d98cfbba626a1465ec718eb7f733844c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2))))
    :qid haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
; Encoding query formula : forall (t: Type0) (l: Pulse.Lib.DequeRef.dq t) (x: FStar.Ghost.erased t)
;   (xs: FStar.Ghost.erased (Prims.list t)) (_xx5: FStar.Ghost.erased (Pulse.Lib.Deque.deque t))
;   (xx: Pulse.Lib.Deque.deque t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p xx _xx5))
;   (yy: Pulse.Lib.Deque.deque t & t) (__: Prims.squash (FStar.Pervasives.Native.snd yy == x))
;   (__: Prims.unit).
;   FStar.Pervasives.Native.snd yy == x
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(89,2-89,8): check_return
; @Pulse.Lib.DequeRef.fst(89,2-89,8): Tm_Return
; @Pulse.Lib.DequeRef.fst(88,2-88,12): check_assert
; @Pulse.Lib.DequeRef.fst(88,2-88,12): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(87,2-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(87,2-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(87,2-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(87,2-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(84,2-84,35): check_assert
; @Pulse.Lib.DequeRef.fst(84,2-84,35): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(83,2-83,14): check_assert
; @Pulse.Lib.DequeRef.fst(83,2-83,14): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(83,2-89,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_back] (...)’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Deque.deque @x0)))
       (HasType @x5 (Pulse.Lib.Deque.deque @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Deque.deque @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Deque.deque @x0) @x4))))
       (HasType @x7 (FStar.Pervasives.Native.tuple2 U_zero U_zero (Pulse.Lib.Deque.deque @x0) @x0))
       (HasType @x8 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x7 @x2))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.DequeRef.fst(77,30-89,8); use=Pulse.Lib.DequeRef.fst(77,30-89,8)
      (or
       label_1
       ;; def=Pulse.Lib.DequeRef.fst(77,30-89,8); use=Pulse.Lib.DequeRef.fst(77,30-89,8)
       (=
        (FStar.Pervasives.Native.snd U_zero U_zero (Pulse.Lib.Deque.deque @x0) @x0 @x7)
        (FStar.Ghost.reveal U_zero @x0 @x2))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_back, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d98cfbba626a1465ec718eb7f733844c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_kinding_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
      (=
       (FStar.Pervasives.Native.snd U_zero U_zero (Pulse.Lib.Deque.deque @x2) @x2 @x3)
       (FStar.Ghost.reveal U_zero @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named refinement_interpretation_Tm_refine_d98cfbba626a1465ec718eb7f733844c))
; haseq for Tm_refine_d98cfbba626a1465ec718eb7f733844c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,30-78,34); use=Pulse.Lib.DequeRef.fst(77,30-78,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x1 @x2))))
    :qid haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
  :named haseqTm_refine_d98cfbba626a1465ec718eb7f733844c))
(declare-fun Tm_refine_84c2f85aae2f0672583402b82dbc7d25 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,46-81,22); use=Pulse.Lib.DequeRef.fst(77,46-81,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,46-81,22); use=Pulse.Lib.DequeRef.fst(77,46-81,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.DequeRef.fst(77,46-81,22); use=Pulse.Lib.DequeRef.fst(77,46-81,22)
      (= @x2 (FStar.Ghost.reveal U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; haseq for Tm_refine_84c2f85aae2f0672583402b82dbc7d25
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.DequeRef.fst(77,46-81,22); use=Pulse.Lib.DequeRef.fst(77,46-81,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2))))
    :qid haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
; Encoding query formula : forall (t: Type0) (l: Pulse.Lib.DequeRef.dq t) (x: FStar.Ghost.erased t)
;   (xs: FStar.Ghost.erased (Prims.list t)) (_xx5: FStar.Ghost.erased (Pulse.Lib.Deque.deque t))
;   (xx: Pulse.Lib.Deque.deque t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p xx _xx5))
;   (yy: Pulse.Lib.Deque.deque t & t) (__: Prims.squash (FStar.Pervasives.Native.snd yy == x))
;   (__: Prims.unit) (__: t) (__: Prims.squash (__ == x)).
;   __ == x
; Context: While encoding a query
; @Pulse.Lib.DequeRef.fst(89,2-89,8): check_return
; @Pulse.Lib.DequeRef.fst(89,2-89,8): Tm_Return
; @Pulse.Lib.DequeRef.fst(88,2-88,12): check_assert
; @Pulse.Lib.DequeRef.fst(88,2-88,12): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(87,2-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(87,2-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(87,2-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(87,2-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(85,14-89,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): check_bind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): Tm_Bind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): check_tot_bind
; @Pulse.Lib.DequeRef.fst(84,36-89,8): Tm_TotBind
; @Pulse.Lib.DequeRef.fst(84,2-84,35): check_assert
; @Pulse.Lib.DequeRef.fst(84,2-84,35): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(83,2-83,14): check_assert
; @Pulse.Lib.DequeRef.fst(83,2-83,14): Tm_ProofHintWithBinders
; @Pulse.Lib.DequeRef.fst(83,2-89,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.DequeRef.pop_back] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.DequeRef.dq @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.Deque.deque @x0)))
       (HasType @x5 (Pulse.Lib.Deque.deque @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Deque.deque @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.Deque.deque @x0) @x4))))
       (HasType @x7 (FStar.Pervasives.Native.tuple2 U_zero U_zero (Pulse.Lib.Deque.deque @x0) @x0))
       (HasType @x8 (Tm_refine_d98cfbba626a1465ec718eb7f733844c @x0 @x7 @x2))
       (HasType @x9 Prims.unit)
       (HasType @x10 @x0)
       (HasType @x11 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x10 @x0 @x2)))
      ;; def=Pulse.Lib.DequeRef.fst(77,46-81,22); use=Pulse.Lib.DequeRef.fst(77,46-81,22)
      (or
       label_1
       ;; def=Pulse.Lib.DequeRef.fst(77,46-81,22); use=Pulse.Lib.DequeRef.fst(77,46-81,22)
       (= @x10 (FStar.Ghost.reveal U_zero @x0 @x2))))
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

; QUERY ID: (Pulse.Lib.DequeRef.pop_back, 2)
; STATUS: unsat
