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
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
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
(declare-fun Pulse.Lib.Box.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Box.pts_to@tok () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; Constructor
(declare-fun Pulse.Lib.LinkedList.Iter.Mkiter (Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box (Term) Term)
; Projector
(declare-fun Pulse.Lib.LinkedList.Iter.Mkiter_@orig (Term) Term)
; Projector
(declare-fun Pulse.Lib.LinkedList.Iter.Mkiter_@t (Term) Term)
(declare-fun Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box (Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.LinkedList.Iter.iter (Term) Term)
; token
(declare-fun Pulse.Lib.LinkedList.Iter.iter@tok () Term)
(declare-fun Pulse.Lib.LinkedList.llist (Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; [@@@ Pulse.Lib.Core.mkey]b: box a -> v: a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7670bae0352c407d829ca9817ff9c8db () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Discriminator definition
(define-fun is-Pulse.Lib.LinkedList.Iter.Mkiter ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (=
   __@x0
   (Pulse.Lib.LinkedList.Iter.Mkiter
    (Pulse.Lib.LinkedList.Iter.Mkiter_@t __@x0)
    (Pulse.Lib.LinkedList.Iter.Mkiter_@orig __@x0)
    (Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Box.has_pts_to_box; Namespace Pulse.Lib.Box
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Box.pts_to@tok))
  :named @kick_partial_app_6926537299b07b7ed8a5a0f8b7cb1026))
; interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(37,15-40,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7670bae0352c407d829ca9817ff9c8db)
     (and
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(37,15-40,25)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.Lib.Box.box @x1))
          (HasType @x3 PulseCore.FractionalPermission.perm)
          (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(37,15-40,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db.2))
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(37,15-40,25)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Pulse.Lib.Box.box @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db.3))
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(37,15-40,25)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.Lib.Box.box @x1))
          (HasType @x3 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
    :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
  :named Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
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
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 111 (Term_constr_id (Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Lib.LinkedList.Iter.Mkiter))
  :named constructor_distinct_Pulse.Lib.LinkedList.Iter.Mkiter))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@x0 Term))
   (! (= 104 (Term_constr_id (Pulse.Lib.LinkedList.Iter.iter @x0)))
    :pattern ((Pulse.Lib.LinkedList.Iter.iter @x0))
    :qid constructor_distinct_Pulse.Lib.LinkedList.Iter.iter))
  :named constructor_distinct_Pulse.Lib.LinkedList.Iter.iter))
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
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)
      (Pulse.Lib.LinkedList.Iter.iter @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.LinkedList.llist @x4))
      (HasTypeFuel @u0 @x3 (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)
       (Pulse.Lib.LinkedList.Iter.iter @x4)))
    :qid data_elim_Pulse.Lib.LinkedList.Iter.Mkiter))
  :named data_elim_Pulse.Lib.LinkedList.Iter.Mkiter))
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
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.LinkedList.llist @x1))
      (HasTypeFuel @u0 @x3 (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x1))))
     (HasTypeFuel
      @u0
      (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)
      (Pulse.Lib.LinkedList.Iter.iter @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)
       (Pulse.Lib.LinkedList.Iter.iter @x1)))
    :qid data_typing_intro_Pulse.Lib.LinkedList.Iter.Mkiter@tok))
  :named data_typing_intro_Pulse.Lib.LinkedList.Iter.Mkiter@tok))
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
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; fresh token
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! (= 105 (Term_constr_id Pulse.Lib.LinkedList.Iter.iter@tok))
  :named fresh_token_Pulse.Lib.LinkedList.Iter.iter@tok))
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
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.LinkedList.Iter.iter @x2))
     (and
      (is-Pulse.Lib.LinkedList.Iter.Mkiter @x1)
      (= @x2 (Pulse.Lib.LinkedList.Iter.Mkiter_@t @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.LinkedList.Iter.iter @x2)))
    :qid fuel_guarded_inversion_Pulse.Lib.LinkedList.Iter.iter))
  :named fuel_guarded_inversion_Pulse.Lib.LinkedList.Iter.iter))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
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
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(37,4-37,10); use=Pulse.Lib.Box.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Box.pts_to@tok Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
     ;; def=Pulse.Lib.Box.fsti(37,4-37,10); use=Pulse.Lib.Box.fsti(37,4-37,10)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Box.pts_to@tok @x1) @x2) @x3) @x4)
        (Pulse.Lib.Box.pts_to @x1 @x2 @x3 @x4))
       :pattern ((Pulse.Lib.Box.pts_to @x1 @x2 @x3 @x4))
       :qid function_token_typing_Pulse.Lib.Box.pts_to.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Box.pts_to@tok))
    :qid function_token_typing_Pulse.Lib.Box.pts_to))
  :named function_token_typing_Pulse.Lib.Box.pts_to))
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
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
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
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! (and
   (IsTotFun Pulse.Lib.LinkedList.Iter.iter@tok)
   ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      (HasType (Pulse.Lib.LinkedList.Iter.iter @x0) (Tm_type U_zero)))
     :pattern ((Pulse.Lib.LinkedList.Iter.iter @x0))
     :qid kinding_Pulse.Lib.LinkedList.Iter.iter@tok)))
  :named kinding_Pulse.Lib.LinkedList.Iter.iter@tok))
; kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! (HasType
   Tm_arrow_7670bae0352c407d829ca9817ff9c8db
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
; Lemma: Pulse.Lib.Box.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Box.pts_to_timeless; Namespace Pulse.Lib.Box
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Box.box @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 @x0))
     ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fsti(50,10-50,36)
     (Valid
      ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fsti(50,10-50,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.Box.pts_to_timeless))
  :named lemma_Pulse.Lib.Box.pts_to_timeless))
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
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(33,2-33,9); use=Pulse.Lib.LinkedList.Iter.fst(33,2-33,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box @x0 @x1)
     (Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box @x1))
    :pattern ((Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box @x0 @x1))
    :qid proj_equation_Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box))
  :named proj_equation_Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box))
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
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box (Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2))
     @x2)
    :pattern ((Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box))
  :named projection_inverse_Pulse.Lib.LinkedList.Iter.Mkiter_@cur_box))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.LinkedList.Iter.Mkiter_@orig (Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.LinkedList.Iter.Mkiter_@orig))
  :named projection_inverse_Pulse.Lib.LinkedList.Iter.Mkiter_@orig))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.LinkedList.Iter.Mkiter_@t (Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Lib.LinkedList.Iter.Mkiter @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.LinkedList.Iter.Mkiter_@t))
  :named projection_inverse_Pulse.Lib.LinkedList.Iter.Mkiter_@t))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)
      (Pulse.Lib.LinkedList.Iter.iter @x4))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.LinkedList.Iter.Mkiter @x1 @x2 @x3)
       (Pulse.Lib.LinkedList.Iter.iter @x4)))
    :qid subterm_ordering_Pulse.Lib.LinkedList.Iter.Mkiter))
  :named subterm_ordering_Pulse.Lib.LinkedList.Iter.Mkiter))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(37,4-37,10); use=Pulse.Lib.Box.fsti(37,4-37,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Box.pts_to@tok @x0) @x1) @x2) @x3)
     (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Box.pts_to@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_Pulse.Lib.Box.pts_to))
  :named token_correspondence_Pulse.Lib.Box.pts_to))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.iter; Namespace Pulse.Lib.LinkedList.Iter; Name Pulse.Lib.LinkedList.Iter.Mkiter; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9); use=Pulse.Lib.LinkedList.Iter.fst(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.LinkedList.Iter.iter@tok @x0) (Pulse.Lib.LinkedList.Iter.iter @x0))
    :pattern ((ApplyTT Pulse.Lib.LinkedList.Iter.iter@tok @x0))
    :pattern ((Pulse.Lib.LinkedList.Iter.iter @x0))
    :qid token_correspondence_Pulse.Lib.LinkedList.Iter.iter@tok))
  :named token_correspondence_Pulse.Lib.LinkedList.Iter.iter@tok))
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
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(37,4-37,10); use=Pulse.Lib.Box.fsti(37,4-37,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Box.box @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 @x0))
     (HasType (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Box.pts_to))
  :named typing_Pulse.Lib.Box.pts_to))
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
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(33,2-33,9); use=Pulse.Lib.LinkedList.Iter.fst(33,2-33,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0)))
     (HasType
      (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box @x0 @x1)
      (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x0))))
    :pattern ((Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box @x0 @x1))
    :qid typing_Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box))
  :named typing_Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box))
; free var typing
;;; Fact-ids: Name Pulse.Lib.LinkedList.llist; Namespace Pulse.Lib.LinkedList
(assert
 (! ;; def=Pulse.Lib.LinkedList.fsti(26,4-26,9); use=Pulse.Lib.LinkedList.fsti(26,4-26,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.Lib.LinkedList.llist @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.LinkedList.llist @x0))
    :qid typing_Pulse.Lib.LinkedList.llist))
  :named typing_Pulse.Lib.LinkedList.llist))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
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
(declare-fun Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
      (= @x2 (Pulse.Lib.LinkedList.Iter.Mkiter @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; haseq for Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; Encoding query formula : forall (t: Type0)
;   (x: Pulse.Lib.LinkedList.llist t)
;   ('l: FStar.Ghost.erased (Prims.list t))
;   (cur_box: Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist t))
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (__: Prims.squash (it == Pulse.Lib.LinkedList.Iter.Mkiter x cur_box)).
;   Pulse.Lib.Box.pts_to cur_box x == Pulse.Lib.Box.pts_to it.cur_box x
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.create_iter] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x4 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x5 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x4 @x0 @x1 @x3)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(61,11-61,47); use=Pulse.Lib.LinkedList.Iter.fst(61,11-61,47)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(61,11-61,47); use=Pulse.Lib.LinkedList.Iter.fst(61,11-61,47)
       (=
        (Pulse.Lib.Box.pts_to (Pulse.Lib.LinkedList.llist @x0) @x3 (BoxReal 1.0) @x1)
        (Pulse.Lib.Box.pts_to
         (Pulse.Lib.LinkedList.llist @x0)
         (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__cur_box @x0 @x4)
         (BoxReal 1.0)
         @x1))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.create_iter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig (Term Term) Term)
(declare-fun Pulse.Lib.LinkedList.is_list (Term Term Term) Term)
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
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(32,2-32,6); use=Pulse.Lib.LinkedList.Iter.fst(32,2-32,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x1)
     (Pulse.Lib.LinkedList.Iter.Mkiter_@orig @x1))
    :pattern ((Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x1))
    :qid proj_equation_Pulse.Lib.LinkedList.Iter.Mkiter_@orig))
  :named proj_equation_Pulse.Lib.LinkedList.Iter.Mkiter_@orig))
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
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(32,2-32,6); use=Pulse.Lib.LinkedList.Iter.fst(32,2-32,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0)))
     (HasType
      (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x1)
      (Pulse.Lib.LinkedList.llist @x0)))
    :pattern ((Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x1))
    :qid typing_Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig))
  :named typing_Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig))
; free var typing
;;; Fact-ids: Name Pulse.Lib.LinkedList.is_list; Namespace Pulse.Lib.LinkedList
(assert
 (! ;; def=Pulse.Lib.LinkedList.fsti(28,4-28,11); use=Pulse.Lib.LinkedList.fsti(28,4-28,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.LinkedList.llist @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (Pulse.Lib.LinkedList.is_list @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.LinkedList.is_list @x0 @x1 @x2))
    :qid typing_Pulse.Lib.LinkedList.is_list))
  :named typing_Pulse.Lib.LinkedList.is_list))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
      (= @x2 (Pulse.Lib.LinkedList.Iter.Mkiter @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; haseq for Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; Encoding query formula : forall (t: Type0)
;   (x: Pulse.Lib.LinkedList.llist t)
;   ('l: FStar.Ghost.erased (Prims.list t))
;   (cur_box: Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist t))
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (__: Prims.squash (it == Pulse.Lib.LinkedList.Iter.Mkiter x cur_box))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.LinkedList.is_list x 'l == Pulse.Lib.LinkedList.is_list it.orig 'l
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.create_iter] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x4 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x5 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x4 @x0 @x1 @x3))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(66,29-67,36); use=Pulse.Lib.LinkedList.Iter.fst(66,29-67,36)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(66,29-67,36); use=Pulse.Lib.LinkedList.Iter.fst(66,29-67,36)
       (=
        (Pulse.Lib.LinkedList.is_list
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2))
        (Pulse.Lib.LinkedList.is_list
         @x0
         (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x4)
         (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.create_iter, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.LinkedList.Iter.llist_of (Term Term) Term)
; Equation for Pulse.Lib.LinkedList.Iter.llist_of
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.llist_of; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-37,12); use=Pulse.Lib.LinkedList.Iter.fst(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.LinkedList.Iter.llist_of @x0 @x1)
     (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x1))
    :pattern ((Pulse.Lib.LinkedList.Iter.llist_of @x0 @x1))
    :qid equation_Pulse.Lib.LinkedList.Iter.llist_of))
  :named equation_Pulse.Lib.LinkedList.Iter.llist_of))
; free var typing
;;; Fact-ids: Name Pulse.Lib.LinkedList.Iter.llist_of; Namespace Pulse.Lib.LinkedList.Iter
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-37,12); use=Pulse.Lib.LinkedList.Iter.fst(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0)))
     (HasType (Pulse.Lib.LinkedList.Iter.llist_of @x0 @x1) (Pulse.Lib.LinkedList.llist @x0)))
    :pattern ((Pulse.Lib.LinkedList.Iter.llist_of @x0 @x1))
    :qid typing_Pulse.Lib.LinkedList.Iter.llist_of))
  :named typing_Pulse.Lib.LinkedList.Iter.llist_of))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
      (= @x2 (Pulse.Lib.LinkedList.Iter.Mkiter @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; haseq for Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; Encoding query formula : forall (t: Type0)
;   (x: Pulse.Lib.LinkedList.llist t)
;   ('l: FStar.Ghost.erased (Prims.list t))
;   (cur_box: Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist t))
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (__: Prims.squash (it == Pulse.Lib.LinkedList.Iter.Mkiter x cur_box))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.LinkedList.Iter.llist_of it == x
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(69,2-69,4): check_return
; @Pulse.Lib.LinkedList.Iter.fst(69,2-69,4): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(68,2-68,25): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(68,2-68,25): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(58,28-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(58,28-69,4): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(58,28-69,4): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.create_iter] (...)’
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
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x4 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x5 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x4 @x0 @x1 @x3))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
       (= (Pulse.Lib.LinkedList.Iter.llist_of @x0 @x4) @x1)))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.create_iter, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_kinding_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
      (= @x2 (Pulse.Lib.LinkedList.Iter.Mkiter @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named refinement_interpretation_Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
; haseq for Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(31,5-59,49); use=Pulse.Lib.LinkedList.Iter.fst(52,35-59,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
  :named haseqTm_refine_ad062c50d98b1bdd7de6cc2df41f7459))
(declare-fun Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68))
  :named refinement_kinding_Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
      (= (Pulse.Lib.LinkedList.Iter.llist_of @x2 @x3) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68))
  :named refinement_interpretation_Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68))
; haseq for Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x0 @x1 @x2))))
    :qid haseqTm_refine_ef88e1ff9d18a36e5fa864aab730fd68))
  :named haseqTm_refine_ef88e1ff9d18a36e5fa864aab730fd68))
; Encoding query formula : forall (t: Type0) (x: Pulse.Lib.LinkedList.llist t) ('l: FStar.Ghost.erased (Prims.list t))
;   (cur_box: Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist t)) (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (__: Prims.squash (it == Pulse.Lib.LinkedList.Iter.Mkiter x cur_box)) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Pulse.Lib.LinkedList.Iter.iter t)
;   (__: Prims.squash (Pulse.Lib.LinkedList.Iter.llist_of __ == x)).
;   Pulse.Lib.LinkedList.Iter.llist_of __ == x
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(69,2-69,4): check_return
; @Pulse.Lib.LinkedList.Iter.fst(69,2-69,4): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(68,2-68,25): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(68,2-68,25): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(66,2-67,48): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(64,2-69,4): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(61,2-61,61): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(58,28-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(58,28-69,4): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(58,28-69,4): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(57,1-69,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.create_iter] (...)’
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
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (Pulse.Lib.Box.box (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x4 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x5 (Tm_refine_ad062c50d98b1bdd7de6cc2df41f7459 @x4 @x0 @x1 @x3))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x10 (Tm_refine_ef88e1ff9d18a36e5fa864aab730fd68 @x0 @x9 @x1)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-56,32); use=Pulse.Lib.LinkedList.Iter.fst(54,18-56,32)
       (= (Pulse.Lib.LinkedList.Iter.llist_of @x0 @x9) @x1)))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.create_iter, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_09411b4f440fd5a2aaf47926e814c247 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
  :named refinement_kinding_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
      (iff
       ;; def=Pulse.Lib.LinkedList.fsti(34,18-34,19); use=Pulse.Lib.LinkedList.fsti(34,18-34,19)
       (BoxBool_proj_0 @x2)
       ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
       (= @x3 (FStar.Ghost.hide U_zero (Prims.list U_zero @x4) (Prims.Nil U_zero @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
  :named refinement_interpretation_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
; haseq for Tm_refine_09411b4f440fd5a2aaf47926e814c247
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2))))
    :qid haseqTm_refine_09411b4f440fd5a2aaf47926e814c247))
  :named haseqTm_refine_09411b4f440fd5a2aaf47926e814c247))
; Encoding query formula : forall (t: Type0)
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t))
;   (remaining: FStar.Ghost.erased (Prims.list t))
;   (_cur5: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (cur: Pulse.Lib.LinkedList.llist t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p cur _cur5))
;   (b: Prims.bool)
;   (__: Prims.squash (b <==> remaining == [])).
;   Prims.op_Negation b <==> Cons? remaining
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(92,2-92,7): check_return
; @Pulse.Lib.LinkedList.Iter.fst(92,2-92,7): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(89,2-89,38): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(89,2-89,38): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(80,2-80,40): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(80,2-80,40): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(80,2-92,7): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.has_next] (...)’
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
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x5 (Pulse.Lib.LinkedList.llist @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.LinkedList.llist @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.LinkedList.llist @x0) @x4))))
       (HasType @x7 Prims.bool)
       (HasType @x8 (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x7 @x3 @x0)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-92,7); use=Pulse.Lib.LinkedList.Iter.fst(74,43-92,7)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-92,7); use=Pulse.Lib.LinkedList.Iter.fst(74,43-92,7)
       (iff
        (not (BoxBool_proj_0 @x7))
        ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
        (BoxBool_proj_0
         (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3))))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.has_next, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_09411b4f440fd5a2aaf47926e814c247 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
  :named refinement_kinding_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
      (iff
       ;; def=Pulse.Lib.LinkedList.fsti(34,18-34,19); use=Pulse.Lib.LinkedList.fsti(34,18-34,19)
       (BoxBool_proj_0 @x2)
       ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
       (= @x3 (FStar.Ghost.hide U_zero (Prims.list U_zero @x4) (Prims.Nil U_zero @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
  :named refinement_interpretation_Tm_refine_09411b4f440fd5a2aaf47926e814c247))
; haseq for Tm_refine_09411b4f440fd5a2aaf47926e814c247
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39); use=Pulse.Lib.LinkedList.Iter.fst(73,32-80,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x0 @x1 @x2))))
    :qid haseqTm_refine_09411b4f440fd5a2aaf47926e814c247))
  :named haseqTm_refine_09411b4f440fd5a2aaf47926e814c247))
(declare-fun Tm_refine_9df69d117d16445dfe63bd84ced97bcd (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9df69d117d16445dfe63bd84ced97bcd))
  :named refinement_kinding_Tm_refine_9df69d117d16445dfe63bd84ced97bcd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
      (iff
       ;; def=Pulse.Lib.LinkedList.Iter.fst(78,16-78,17); use=Pulse.Lib.LinkedList.Iter.fst(78,16-78,17)
       (BoxBool_proj_0 @x2)
       ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x3 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x3) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9df69d117d16445dfe63bd84ced97bcd))
  :named refinement_interpretation_Tm_refine_9df69d117d16445dfe63bd84ced97bcd))
; haseq for Tm_refine_9df69d117d16445dfe63bd84ced97bcd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x0 @x1 @x2))))
    :qid haseqTm_refine_9df69d117d16445dfe63bd84ced97bcd))
  :named haseqTm_refine_9df69d117d16445dfe63bd84ced97bcd))
; Encoding query formula : forall (t: Type0) (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t)) (remaining: FStar.Ghost.erased (Prims.list t))
;   (_cur5: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t)) (cur: Pulse.Lib.LinkedList.llist t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p cur _cur5)) (b: Prims.bool)
;   (__: Prims.squash (b <==> remaining == [])) (__: Prims.bool)
;   (__: Prims.squash (__ <==> Cons? remaining)).
;   __ <==> Cons? remaining
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(92,2-92,7): check_return
; @Pulse.Lib.LinkedList.Iter.fst(92,2-92,7): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(89,2-89,38): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(89,2-89,38): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(83,30-92,7): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(80,41-92,7): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(80,2-80,40): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(80,2-80,40): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(80,2-92,7): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.has_next] (...)’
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
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x5 (Pulse.Lib.LinkedList.llist @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.LinkedList.llist @x0)
          @x5
          (FStar.Ghost.reveal U_zero (Pulse.Lib.LinkedList.llist @x0) @x4))))
       (HasType @x7 Prims.bool)
       (HasType @x8 (Tm_refine_09411b4f440fd5a2aaf47926e814c247 @x7 @x3 @x0))
       (HasType @x9 Prims.bool)
       (HasType @x10 (Tm_refine_9df69d117d16445dfe63bd84ced97bcd @x9 @x0 @x3)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
       (iff
        ;; def=Pulse.Lib.LinkedList.Iter.fst(78,16-78,17); use=Pulse.Lib.LinkedList.Iter.fst(78,16-78,17)
        (BoxBool_proj_0 @x9)
        ;; def=Pulse.Lib.LinkedList.Iter.fst(74,48-78,38); use=Pulse.Lib.LinkedList.Iter.fst(74,43-78,38)
        (BoxBool_proj_0
         (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3))))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.has_next, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t))
;   (remaining: FStar.Ghost.erased (Prims.list t))
;   (__: Prims.squash (Cons? remaining))
;   (cur: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (c: Pulse.Lib.LinkedList.llist t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p c cur)).
;   Cons? remaining
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(113,10-113,16): core_check_term_at_type
; @Pulse.Lib.LinkedList.Iter.fst(113,10-113,16): st
; @Pulse.Lib.LinkedList.Iter.fst(113,10-113,16): Tm_ST
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-131,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.next] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType
        @x4
        (Prims.squash
         (Prims.b2t
          (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3)))))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x6 (Pulse.Lib.LinkedList.llist @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.LinkedList.llist @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.LinkedList.llist @x0) @x5)))))
      ;; def=Pulse.Lib.LinkedList.fsti(36,51-36,58); use=Pulse.Lib.LinkedList.Iter.fst(113,10-113,14)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.fsti(36,51-36,58); use=Pulse.Lib.LinkedList.Iter.fst(113,10-113,14)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3)))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.next, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named refinement_kinding_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
      (=
       @x2
       (FStar.List.Tot.Base.hd U_zero @x3 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named refinement_interpretation_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; haseq for Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2))))
    :qid haseqTm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named haseqTm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; Encoding query formula : forall (t: Type0) (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t)) (remaining: FStar.Ghost.erased (Prims.list t))
;   (__: Prims.squash (Cons? remaining)) (cur: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (c: Pulse.Lib.LinkedList.llist t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p c cur)) (v: t)
;   (__: Prims.squash (v == FStar.List.Tot.Base.hd remaining)).
;   Cons? remaining
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(116,17-116,28): st
; @Pulse.Lib.LinkedList.Iter.fst(116,17-116,28): Tm_ST
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-131,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.next] (...)’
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
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType
        @x4
        (Prims.squash
         (Prims.b2t
          (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3)))))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x6 (Pulse.Lib.LinkedList.llist @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.LinkedList.llist @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.LinkedList.llist @x0) @x5))))
       (HasType @x8 @x0)
       (HasType @x9 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x8 @x0 @x3)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-116,28); use=Pulse.Lib.LinkedList.Iter.fst(96,28-116,26)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-116,28); use=Pulse.Lib.LinkedList.Iter.fst(96,28-116,26)
       (BoxBool_proj_0
        (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3)))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.next, 2)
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
(declare-fun Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named refinement_kinding_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
      (=
       @x2
       (FStar.List.Tot.Base.hd U_zero @x3 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named refinement_interpretation_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; haseq for Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2))))
    :qid haseqTm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named haseqTm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
(declare-fun Tm_refine_9820d270a8e774acd992bdb2d396f706 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9820d270a8e774acd992bdb2d396f706))
  :named refinement_kinding_Tm_refine_9820d270a8e774acd992bdb2d396f706))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-116,26); use=Pulse.Lib.LinkedList.Iter.fst(96,28-116,26)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
      (=
       (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x4)
       (Prims.__proj__Cons__item__tl
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9820d270a8e774acd992bdb2d396f706))
  :named refinement_interpretation_Tm_refine_9820d270a8e774acd992bdb2d396f706))
; haseq for Tm_refine_9820d270a8e774acd992bdb2d396f706
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2))))
    :qid haseqTm_refine_9820d270a8e774acd992bdb2d396f706))
  :named haseqTm_refine_9820d270a8e774acd992bdb2d396f706))
; Encoding query formula : forall (t: Type0) (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t)) (remaining: FStar.Ghost.erased (Prims.list t))
;   (__: Prims.squash (Cons? remaining)) (cur: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (c: Pulse.Lib.LinkedList.llist t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p c cur)) (v: t)
;   (__: Prims.squash (v == FStar.List.Tot.Base.hd remaining))
;   (next_cur: Pulse.Lib.LinkedList.llist t) (tl: FStar.Ghost.erased (Prims.list t))
;   (__: Prims.squash (Cons? remaining /\ tl == remaining.tl)) (__: Prims.unit) (__: Prims.unit).
;   remaining == v :: tl
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(131,2-131,3): check_return
; @Pulse.Lib.LinkedList.Iter.fst(131,2-131,3): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(129,2-129,31): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(129,2-129,31): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(118,2-118,12): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(118,2-118,12): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-131,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.next] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType
        @x4
        (Prims.squash
         (Prims.b2t
          (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3)))))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x6 (Pulse.Lib.LinkedList.llist @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.LinkedList.llist @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.LinkedList.llist @x0) @x5))))
       (HasType @x8 @x0)
       (HasType @x9 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x8 @x0 @x3))
       (HasType @x10 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x11 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x12 (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x3 @x11))
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
       (=
        @x3
        (FStar.Ghost.hide
         U_zero
         (Prims.list U_zero @x0)
         (Prims.Cons U_zero @x0 @x8 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x11))))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.next, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named refinement_kinding_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
      (=
       @x2
       (FStar.List.Tot.Base.hd U_zero @x3 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named refinement_interpretation_Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
; haseq for Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39); use=Pulse.Lib.LinkedList.Iter.fst(96,28-105,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x0 @x1 @x2))))
    :qid haseqTm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
  :named haseqTm_refine_d2ba9420bf7b9396fbf399f0c6dce973))
(declare-fun Tm_refine_9820d270a8e774acd992bdb2d396f706 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9820d270a8e774acd992bdb2d396f706))
  :named refinement_kinding_Tm_refine_9820d270a8e774acd992bdb2d396f706))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-116,26); use=Pulse.Lib.LinkedList.Iter.fst(96,28-116,26)
      (BoxBool_proj_0
       (Prims.uu___is_Cons U_zero @x2 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
      (=
       (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x4)
       (Prims.__proj__Cons__item__tl
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x2) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9820d270a8e774acd992bdb2d396f706))
  :named refinement_interpretation_Tm_refine_9820d270a8e774acd992bdb2d396f706))
; haseq for Tm_refine_9820d270a8e774acd992bdb2d396f706
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9); use=Pulse.Lib.LinkedList.Iter.fst(96,28-118,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x1 @x2))))
    :qid haseqTm_refine_9820d270a8e774acd992bdb2d396f706))
  :named haseqTm_refine_9820d270a8e774acd992bdb2d396f706))
(declare-fun Tm_refine_8ec0297830a6df749d1027e47320e11b (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8ec0297830a6df749d1027e47320e11b @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8ec0297830a6df749d1027e47320e11b @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8ec0297830a6df749d1027e47320e11b))
  :named refinement_kinding_Tm_refine_8ec0297830a6df749d1027e47320e11b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8ec0297830a6df749d1027e47320e11b @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
      (=
       @x2
       (FStar.Ghost.hide
        U_zero
        (Prims.list U_zero @x3)
        (Prims.Cons U_zero @x3 @x4 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x3) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8ec0297830a6df749d1027e47320e11b @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8ec0297830a6df749d1027e47320e11b))
  :named refinement_interpretation_Tm_refine_8ec0297830a6df749d1027e47320e11b))
; haseq for Tm_refine_8ec0297830a6df749d1027e47320e11b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8ec0297830a6df749d1027e47320e11b @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8ec0297830a6df749d1027e47320e11b @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8ec0297830a6df749d1027e47320e11b))
  :named haseqTm_refine_8ec0297830a6df749d1027e47320e11b))
; Encoding query formula : forall (t: Type0) (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t)) (remaining: FStar.Ghost.erased (Prims.list t))
;   (__: Prims.squash (Cons? remaining)) (cur: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (c: Pulse.Lib.LinkedList.llist t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p c cur)) (v: t)
;   (__: Prims.squash (v == FStar.List.Tot.Base.hd remaining))
;   (next_cur: Pulse.Lib.LinkedList.llist t) (tl: FStar.Ghost.erased (Prims.list t))
;   (__: Prims.squash (Cons? remaining /\ tl == remaining.tl)) (__: Prims.unit) (__: Prims.unit)
;   (__: t) (_tl17: FStar.Ghost.erased (Prims.list t)) (__: Prims.squash (remaining == __ :: _tl17)).
;   remaining == __ :: _tl17
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(131,2-131,3): check_return
; @Pulse.Lib.LinkedList.Iter.fst(131,2-131,3): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(129,2-129,31): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(129,2-129,31): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(127,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(121,2-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(118,2-118,12): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(118,2-118,12): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(113,17-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(110,28-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): check_tot_bind
; @Pulse.Lib.LinkedList.Iter.fst(107,14-131,3): Tm_TotBind
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(107,2-107,13): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(105,2-105,40): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(105,2-131,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.next] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term)
      (@x16 Term)
      (@x17 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType
        @x4
        (Prims.squash
         (Prims.b2t
          (Prims.uu___is_Cons U_zero @x0 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x3)))))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x6 (Pulse.Lib.LinkedList.llist @x0))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.LinkedList.llist @x0)
          @x6
          (FStar.Ghost.reveal U_zero (Pulse.Lib.LinkedList.llist @x0) @x5))))
       (HasType @x8 @x0)
       (HasType @x9 (Tm_refine_d2ba9420bf7b9396fbf399f0c6dce973 @x8 @x0 @x3))
       (HasType @x10 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x11 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x12 (Tm_refine_9820d270a8e774acd992bdb2d396f706 @x0 @x3 @x11))
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 @x0)
       (HasType @x16 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x17 (Tm_refine_8ec0297830a6df749d1027e47320e11b @x3 @x0 @x15 @x16)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(97,45-103,17); use=Pulse.Lib.LinkedList.Iter.fst(97,32-103,17)
       (=
        @x3
        (FStar.Ghost.hide
         U_zero
         (Prims.list U_zero @x0)
         (Prims.Cons U_zero @x0 @x15 (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x16))))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.next, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t))
;   (cur: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   it.orig == Pulse.Lib.LinkedList.Iter.llist_of it
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(157,2-157,9): check_return
; @Pulse.Lib.LinkedList.Iter.fst(157,2-157,9): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(144,2-144,13): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(144,2-144,13): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(142,2-142,33): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(142,2-142,33): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(142,2-157,9): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.finish_iter] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(32,2-157,4); use=Pulse.Lib.LinkedList.Iter.fst(135,35-157,9)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(32,2-157,4); use=Pulse.Lib.LinkedList.Iter.fst(135,35-157,9)
       (=
        (Pulse.Lib.LinkedList.Iter.__proj__Mkiter__item__orig @x0 @x1)
        (Pulse.Lib.LinkedList.Iter.llist_of @x0 @x1))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.finish_iter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ed66238dd7653a834185f230dd177041 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-140,32); use=Pulse.Lib.LinkedList.Iter.fst(135,35-140,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ed66238dd7653a834185f230dd177041 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ed66238dd7653a834185f230dd177041 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed66238dd7653a834185f230dd177041))
  :named refinement_kinding_Tm_refine_ed66238dd7653a834185f230dd177041))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-140,32); use=Pulse.Lib.LinkedList.Iter.fst(135,35-140,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed66238dd7653a834185f230dd177041 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-140,32); use=Pulse.Lib.LinkedList.Iter.fst(135,35-140,32)
      (= @x2 (Pulse.Lib.LinkedList.Iter.llist_of @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ed66238dd7653a834185f230dd177041 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ed66238dd7653a834185f230dd177041))
  :named refinement_interpretation_Tm_refine_ed66238dd7653a834185f230dd177041))
; haseq for Tm_refine_ed66238dd7653a834185f230dd177041
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-140,32); use=Pulse.Lib.LinkedList.Iter.fst(135,35-140,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ed66238dd7653a834185f230dd177041 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ed66238dd7653a834185f230dd177041 @x0 @x1 @x2))))
    :qid haseqTm_refine_ed66238dd7653a834185f230dd177041))
  :named haseqTm_refine_ed66238dd7653a834185f230dd177041))
; Encoding query formula : forall (t: Type0)
;   (it: Pulse.Lib.LinkedList.Iter.iter t)
;   (original: FStar.Ghost.erased (Prims.list t))
;   (cur: FStar.Ghost.erased (Pulse.Lib.LinkedList.llist t))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Pulse.Lib.LinkedList.llist t)
;   (__: Prims.squash (__ == Pulse.Lib.LinkedList.Iter.llist_of it)).
;   __ == Pulse.Lib.LinkedList.Iter.llist_of it
; Context: While encoding a query
; @Pulse.Lib.LinkedList.Iter.fst(157,2-157,9): check_return
; @Pulse.Lib.LinkedList.Iter.fst(157,2-157,9): Tm_Return
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(154,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): check_bind
; @Pulse.Lib.LinkedList.Iter.fst(151,2-157,9): Tm_Bind
; @Pulse.Lib.LinkedList.Iter.fst(144,2-144,13): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(144,2-144,13): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(142,2-142,33): check_assert
; @Pulse.Lib.LinkedList.Iter.fst(142,2-142,33): Tm_ProofHintWithBinders
; @Pulse.Lib.LinkedList.Iter.fst(142,2-157,9): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.LinkedList.Iter.finish_iter] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.LinkedList.Iter.iter @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0)))
       (HasType @x3 (FStar.Ghost.erased U_zero (Pulse.Lib.LinkedList.llist @x0)))
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (Pulse.Lib.LinkedList.llist @x0))
       (HasType @x7 (Tm_refine_ed66238dd7653a834185f230dd177041 @x6 @x0 @x1)))
      ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-140,32); use=Pulse.Lib.LinkedList.Iter.fst(135,35-140,32)
      (or
       label_1
       ;; def=Pulse.Lib.LinkedList.Iter.fst(37,4-140,32); use=Pulse.Lib.LinkedList.Iter.fst(135,35-140,32)
       (= @x6 (Pulse.Lib.LinkedList.Iter.llist_of @x0 @x1))))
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

; QUERY ID: (Pulse.Lib.LinkedList.Iter.finish_iter, 2)
; STATUS: unsat
