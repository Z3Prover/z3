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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to (Universe Universe Term Term Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@1 (Term) Universe)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@p (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@r (Term) Term)
(declare-fun
 Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to
 (Universe Universe Term Term Term)
 Term)
(declare-fun Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok (Universe Universe) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.has_pts_to (Universe Universe Term Term) Term)
; token
(declare-fun Pulse.Class.PtsTo.has_pts_to@tok (Universe Universe) Term)
(declare-fun Pulse.Class.PtsTo.pts_to (Universe Universe Term) Term)
(declare-fun Pulse.Class.PtsTo.pts_to@tok (Universe Universe) Term)
(declare-fun Pulse.Lib.Box.box (Term) Term)
(declare-fun Pulse.Lib.Box.has_pts_to_box (Term) Term)
(declare-fun Pulse.Lib.Box.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Box.pts_to@tok () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; Constructor
(declare-fun Pulse.Lib.Mutex.Mkmutex (Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Mutex.Mkmutex_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.Mutex.Mkmutex_@l (Term) Term)
; Projector
(declare-fun Pulse.Lib.Mutex.Mkmutex_@r (Term) Term)
(declare-fun Pulse.Lib.Mutex.__proj__Mkmutex__item__l (Term Term) Term)
(declare-fun Pulse.Lib.Mutex.__proj__Mkmutex__item__r (Term Term) Term)
(declare-fun Pulse.Lib.Mutex.lock_inv (Term Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.Mutex.mutex (Term) Term)
; token
(declare-fun Pulse.Lib.Mutex.mutex@tok () Term)
(declare-fun Pulse.Lib.SpinLock.lock () Term)
(declare-fun Pulse.Lib.SpinLock.lock_alive (Term Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 (Term Term Term) Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 (Universe Universe Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_52192ccf60b005b8beaea0609420ebda (Term Term Universe Universe) Term)
; [@@@ Pulse.Lib.Core.mkey]b: box a -> v: a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7670bae0352c407d829ca9817ff9c8db () Term)
; _: a -> slprop
(declare-fun Tm_arrow_76ed604fe76ef0352f298783e25137b6 (Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_9951c26a48dd045e26a4fece2070cb89 (Universe Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c41dce418778d7fc66e83f72373dc1fd (Universe Universe Term) Term)
; projectee: has_pts_to p r -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c96d1222240cb642cd6be6c3fe727663 (Term Term Universe Universe) Term)
; _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_e725f15dd8917c70926d02c810bc8038 (Term Universe) Term)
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
(define-fun is-Pulse.Class.PtsTo.Mkhas_pts_to ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (Pulse.Class.PtsTo.Mkhas_pts_to
    (Pulse.Class.PtsTo.Mkhas_pts_to_@0 __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@1 __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@p __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@r __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Mutex.Mkmutex ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (=
   __@x0
   (Pulse.Lib.Mutex.Mkmutex
    (Pulse.Lib.Mutex.Mkmutex_@a __@x0)
    (Pulse.Lib.Mutex.Mkmutex_@r __@x0)
    (Pulse.Lib.Mutex.Mkmutex_@l __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_16135b4ac8a3acc123735c06debbb846))
  :named @kick_partial_app_16135b4ac8a3acc123735c06debbb846))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_213a4731327c7081c5e01eb900261a2d))
  :named @kick_partial_app_213a4731327c7081c5e01eb900261a2d))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.live; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_2ae6968e28ebe2bbed2066a5ce6ee942))
  :named @kick_partial_app_2ae6968e28ebe2bbed2066a5ce6ee942))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.op_Bar_Subtraction_Greater; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_3435fb14eb7380da0dfef71e97c10570))
  :named @kick_partial_app_3435fb14eb7380da0dfef71e97c10570))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Box.has_pts_to_box; Namespace Pulse.Lib.Box
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Box.pts_to@tok))
  :named @kick_partial_app_6926537299b07b7ed8a5a0f8b7cb1026))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Primitives.read_atomic; Namespace Pulse.Lib.Primitives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_cdf890b41825fe77db97fb883ac72420))
  :named @kick_partial_app_cdf890b41825fe77db97fb883ac72420))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.value_of; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_e39be103d36a722857fef72efc9226c6))
  :named @kick_partial_app_e39be103d36a722857fef72efc9226c6))
; interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u1 @u2 @x3 @x4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x3 @x4 @u2 @u1)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u1 @u2 @x3 @x4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
; interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u1 @u2))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u2 @u1 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u1 @u2)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
; interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x1 @x2 @u3 @u4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x2 @u3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x1 @x2 @u3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
; interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u1 @u2 @x3))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Pulse.Class.PtsTo.has_pts_to @u2 @u1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u1 @u2 @x3)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
; interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u1 @u2 @x3))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u2 @u1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u1 @u2 @x3)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
; interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u1 @u2))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0.2))
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u1 @u2)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
; interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x1 @x2 @u3 @u4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm) (HasType @x7 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663.2))
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x1 @x2 @u3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
; interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,20-16,59); use=Pulse.Class.PtsTo.fst(14,20-16,8)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x1 @u2))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,20-16,59); use=Pulse.Class.PtsTo.fst(14,20-16,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x1 @u2)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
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
; interpretation_Tm_arrow_76ed604fe76ef0352f298783e25137b6
;;; Fact-ids: Name Pulse.Lib.Core.as_atomic; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(761,16-761,58); use=Pulse.Lib.Core.fsti(761,47-761,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x1))
     (and
      ;; def=Pulse.Lib.Core.fsti(761,16-761,58); use=Pulse.Lib.Core.fsti(761,47-761,58)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_76ed604fe76ef0352f298783e25137b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x1)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_76ed604fe76ef0352f298783e25137b6))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_76ed604fe76ef0352f298783e25137b6))
; interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 110 (Term_constr_id (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4)))
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Class.PtsTo.Mkhas_pts_to))
  :named constructor_distinct_Pulse.Class.PtsTo.Mkhas_pts_to))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 101 (Term_constr_id (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
    :pattern ((Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Pulse.Class.PtsTo.has_pts_to))
  :named constructor_distinct_Pulse.Class.PtsTo.has_pts_to))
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
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 111 (Term_constr_id (Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Lib.Mutex.Mkmutex))
  :named constructor_distinct_Pulse.Lib.Mutex.Mkmutex))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@x0 Term))
   (! (= 104 (Term_constr_id (Pulse.Lib.Mutex.mutex @x0)))
    :pattern ((Pulse.Lib.Mutex.mutex @x0))
    :qid constructor_distinct_Pulse.Lib.Mutex.mutex))
  :named constructor_distinct_Pulse.Lib.Mutex.mutex))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
      (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x6 @x7 @u1 @u2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
       (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7)))
    :qid data_elim_Pulse.Class.PtsTo.Mkhas_pts_to))
  :named data_elim_Pulse.Class.PtsTo.Mkhas_pts_to))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3) (Pulse.Lib.Mutex.mutex @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.Box.box @x4))
      (HasTypeFuel @u0 @x3 Pulse.Lib.SpinLock.lock)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3) (Pulse.Lib.Mutex.mutex @x4)))
    :qid data_elim_Pulse.Lib.Mutex.Mkmutex))
  :named data_elim_Pulse.Lib.Mutex.Mkmutex))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x3 @x4 @u1 @u2)))
     (HasTypeFuel
      @u0
      (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
      (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
       (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Pulse.Class.PtsTo.Mkhas_pts_to@tok))
  :named data_typing_intro_Pulse.Class.PtsTo.Mkhas_pts_to@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.Box.box @x1))
      (HasTypeFuel @u0 @x3 Pulse.Lib.SpinLock.lock))
     (HasTypeFuel @u0 (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3) (Pulse.Lib.Mutex.mutex @x1)))
    :pattern ((HasTypeFuel @u0 (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3) (Pulse.Lib.Mutex.mutex @x1)))
    :qid data_typing_intro_Pulse.Lib.Mutex.Mkmutex@tok))
  :named data_typing_intro_Pulse.Lib.Mutex.Mkmutex@tok))
; Equation for Pulse.Lib.Mutex.lock_inv
;;; Fact-ids: Name Pulse.Lib.Mutex.lock_inv; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(38,4-38,12); use=Pulse.Lib.Mutex.fst(38,4-38,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Mutex.lock_inv @x0 @x1 @x2)
     (Pulse.Lib.Core.op_exists_Star U_zero @x0 (Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Mutex.lock_inv @x0 @x1 @x2))
    :qid defn_equation_Pulse.Lib.Mutex.lock_inv))
  :named defn_equation_Pulse.Lib.Mutex.lock_inv))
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
; Equation for Pulse.Class.PtsTo.pts_to
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (=
     (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2)
     (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u1 @u0 @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid equation_Pulse.Class.PtsTo.pts_to))
  :named equation_Pulse.Class.PtsTo.pts_to))
; Equation for Pulse.Lib.Box.has_pts_to_box
;;; Fact-ids: Name Pulse.Lib.Box.has_pts_to_box; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(45,9-45,23); use=Pulse.Lib.Box.fsti(45,9-45,23)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Box.has_pts_to_box @x0)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      U_zero
      U_zero
      (Pulse.Lib.Box.box @x0)
      @x0
      (ApplyTT Pulse.Lib.Box.pts_to@tok @x0)))
    :pattern ((Pulse.Lib.Box.has_pts_to_box @x0))
    :qid equation_Pulse.Lib.Box.has_pts_to_box))
  :named equation_Pulse.Lib.Box.has_pts_to_box))
; Equation for Pulse.Lib.Mutex.lock_inv
;;; Fact-ids: Name Pulse.Lib.Mutex.lock_inv; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(38,4-38,12); use=Pulse.Lib.Mutex.fst(38,4-38,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Pulse.Lib.Mutex.lock_inv @x0 @x1 @x2))
     ;; def=Pulse.Lib.Mutex.fst(39,2-39,30); use=Pulse.Lib.Mutex.fst(39,2-39,30)
     (Valid
      ;; def=Pulse.Lib.Mutex.fst(39,2-39,30); use=Pulse.Lib.Mutex.fst(39,2-39,30)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       @x0
       (Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 @x0 @x1 @x2))))
    :pattern ((Pulse.Lib.Mutex.lock_inv @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Mutex.lock_inv))
  :named equation_Pulse.Lib.Mutex.lock_inv))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; fresh token
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 102 (Term_constr_id (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1)))
    :pattern ((Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
    :qid fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
  :named fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
; fresh token
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! (= 105 (Term_constr_id Pulse.Lib.Mutex.mutex@tok)) :named fresh_token_Pulse.Lib.Mutex.mutex@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.has_pts_to @u2 @u3 @x4 @x5))
     (and
      (is-Pulse.Class.PtsTo.Mkhas_pts_to @x1)
      (= @u2 (Pulse.Class.PtsTo.Mkhas_pts_to_@0 @x1))
      (= @u3 (Pulse.Class.PtsTo.Mkhas_pts_to_@1 @x1))
      (= @x4 (Pulse.Class.PtsTo.Mkhas_pts_to_@p @x1))
      (= @x5 (Pulse.Class.PtsTo.Mkhas_pts_to_@r @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.has_pts_to @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Pulse.Class.PtsTo.has_pts_to))
  :named fuel_guarded_inversion_Pulse.Class.PtsTo.has_pts_to))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.Mutex.mutex @x2))
     (and (is-Pulse.Lib.Mutex.Mkmutex @x1) (= @x2 (Pulse.Lib.Mutex.Mkmutex_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.Mutex.mutex @x2)))
    :qid fuel_guarded_inversion_Pulse.Lib.Mutex.mutex))
  :named fuel_guarded_inversion_Pulse.Lib.Mutex.mutex))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1)
     (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u0 @u1))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1))
    :qid function_token_typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
  :named function_token_typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
; function token typing
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Class.PtsTo.pts_to@tok @u0 @u1)
     (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u0 @u1))
    :pattern ((Pulse.Class.PtsTo.pts_to@tok @u0 @u1))
    :qid function_token_typing_Pulse.Class.PtsTo.pts_to))
  :named function_token_typing_Pulse.Class.PtsTo.pts_to))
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
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock
(assert
 (! (HasType Pulse.Lib.SpinLock.lock (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.SpinLock.lock))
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
; interpretation_Tm_abs_4c5e7388d1900855919a0f5cff61ffd1
;;; Fact-ids: Name Pulse.Lib.Mutex.lock_inv; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(39,13-39,30); use=Pulse.Lib.Mutex.fst(39,13-39,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero) (Pulse.Lib.Box.box @x1))
           @x1)
          (Pulse.Lib.Box.has_pts_to_box @x1))
         @x2)
        (BoxReal 1.0))
       @x0)
      (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_4c5e7388d1900855919a0f5cff61ffd1))
  :named interpretation_Tm_abs_4c5e7388d1900855919a0f5cff61ffd1))
; interpretation_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,0-17,1); use=Pulse.Class.PtsTo.fst(14,0-17,1)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u2 @u3 @x4) @x0) @x1)
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u3 @u2 @x4 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
  :named interpretation_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! (and
   ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
     :pattern ((Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
     :qid kinding_Pulse.Class.PtsTo.has_pts_to@tok))
   ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2))
     :qid kinding_Pulse.Class.PtsTo.has_pts_to@tok.1))
   ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType
       (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) @u0))))
     :pattern ((Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
     :qid kinding_Pulse.Class.PtsTo.has_pts_to@tok.2)))
  :named kinding_Pulse.Class.PtsTo.has_pts_to@tok))
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! (and
   (IsTotFun Pulse.Lib.Mutex.mutex@tok)
   ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      (HasType (Pulse.Lib.Mutex.mutex @x0) (Tm_type U_zero)))
     :pattern ((Pulse.Lib.Mutex.mutex @x0))
     :qid kinding_Pulse.Lib.Mutex.mutex@tok)))
  :named kinding_Pulse.Lib.Mutex.mutex@tok))
; kinding_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u0 @u1 @x2 @x3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u0 @u1 @x2 @x3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0) @u1))))
    :qid kinding_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
  :named kinding_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
; kinding_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u0 @u1)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u0 @u1)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
  :named kinding_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
; kinding_Tm_arrow_52192ccf60b005b8beaea0609420ebda
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x0 @x1 @u2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x0 @x1 @u2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2))))
    :qid kinding_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
  :named kinding_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
; kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! (HasType
   Tm_arrow_7670bae0352c407d829ca9817ff9c8db
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
; kinding_Tm_arrow_76ed604fe76ef0352f298783e25137b6
;;; Fact-ids: Name Pulse.Lib.Core.as_atomic; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(761,16-761,58); use=Pulse.Lib.Core.fsti(761,47-761,58)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_76ed604fe76ef0352f298783e25137b6))
  :named kinding_Tm_arrow_76ed604fe76ef0352f298783e25137b6))
; kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; kinding_Tm_arrow_9951c26a48dd045e26a4fece2070cb89
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u0 @u1 @x2)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u0 @u1 @x2)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
  :named kinding_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
; kinding_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u0 @u1 @x2)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u0 @u1 @x2)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
  :named kinding_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
; kinding_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u0 @u1)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u1)) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u0 @u1)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u1)) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
  :named kinding_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
; kinding_Tm_arrow_c96d1222240cb642cd6be6c3fe727663
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x0 @x1 @u2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x0 @x1 @u2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2))))
    :qid kinding_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
  :named kinding_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
; kinding_Tm_arrow_e725f15dd8917c70926d02c810bc8038
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,20-16,59); use=Pulse.Class.PtsTo.fst(14,20-16,8)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
  :named kinding_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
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
; Lemma: Pulse.Lib.Core.timeless_exists
;;; Fact-ids: Name Pulse.Lib.Core.timeless_exists; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0))
      ;; def=Pulse.Lib.Core.fsti(99,14-99,38); use=Pulse.Lib.Core.fsti(99,14-99,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
         (Valid
          ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
          (Pulse.Lib.Core.timeless (ApplyTT @x2 @x3))))
        :qid lemma_Pulse.Lib.Core.timeless_exists.1)))
     ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2)))
    :qid lemma_Pulse.Lib.Core.timeless_exists))
  :named lemma_Pulse.Lib.Core.timeless_exists))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4)
     (Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to @x4))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
  :named proj_equation_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Mutex.__proj__Mkmutex__item__l; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(33,2-33,3); use=Pulse.Lib.Mutex.fst(33,2-33,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x1) (Pulse.Lib.Mutex.Mkmutex_@l @x1))
    :pattern ((Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x1))
    :qid proj_equation_Pulse.Lib.Mutex.Mkmutex_@l))
  :named proj_equation_Pulse.Lib.Mutex.Mkmutex_@l))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Mutex.__proj__Mkmutex__item__r; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-32,3); use=Pulse.Lib.Mutex.fst(32,2-32,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x1) (Pulse.Lib.Mutex.Mkmutex_@r @x1))
    :pattern ((Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x1))
    :qid proj_equation_Pulse.Lib.Mutex.Mkmutex_@r))
  :named proj_equation_Pulse.Lib.Mutex.Mkmutex_@r))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@0 (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @u0)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@0))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@1 (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @u1)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@1))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@1))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@p (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @x2)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@p))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@p))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @x4)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@r (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @x3)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@r))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@r))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Mutex.Mkmutex_@a (Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Mutex.Mkmutex_@a))
  :named projection_inverse_Pulse.Lib.Mutex.Mkmutex_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Mutex.Mkmutex_@l (Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Mutex.Mkmutex_@l))
  :named projection_inverse_Pulse.Lib.Mutex.Mkmutex_@l))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Mutex.Mkmutex_@r (Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Lib.Mutex.Mkmutex @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Mutex.Mkmutex_@r))
  :named projection_inverse_Pulse.Lib.Mutex.Mkmutex_@r))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
      (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
       (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_Pulse.Class.PtsTo.Mkhas_pts_to))
  :named subterm_ordering_Pulse.Class.PtsTo.Mkhas_pts_to))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3) (Pulse.Lib.Mutex.mutex @x4))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Mutex.Mkmutex @x1 @x2 @x3) (Pulse.Lib.Mutex.mutex @x4)))
    :qid subterm_ordering_Pulse.Lib.Mutex.Mkmutex))
  :named subterm_ordering_Pulse.Lib.Mutex.Mkmutex))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1) @x2)
         @x3)
        @x4)
       (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1) @x2)
          @x3)
         @x4))
      :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to.1))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1))
    :qid token_correspondence_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
  :named token_correspondence_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
; name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2) @x3)
     (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2) @x3))
    :pattern ((Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
    :qid token_correspondence_Pulse.Class.PtsTo.has_pts_to@tok))
  :named token_correspondence_Pulse.Class.PtsTo.has_pts_to@tok))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
    (forall ((@x2 Term))
     (! (=
       (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2)
       (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
      :pattern ((ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
      :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
      :qid token_correspondence_Pulse.Class.PtsTo.pts_to.1))
    :pattern ((Pulse.Class.PtsTo.pts_to@tok @u0 @u1))
    :qid token_correspondence_Pulse.Class.PtsTo.pts_to))
  :named token_correspondence_Pulse.Class.PtsTo.pts_to))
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
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex; Namespace Pulse.Lib.Mutex; Name Pulse.Lib.Mutex.Mkmutex; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-31,10); use=Pulse.Lib.Mutex.fst(31,5-31,10)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Mutex.mutex@tok @x0) (Pulse.Lib.Mutex.mutex @x0))
    :pattern ((ApplyTT Pulse.Lib.Mutex.mutex@tok @x0))
    :pattern ((Pulse.Lib.Mutex.mutex @x0))
    :qid token_correspondence_Pulse.Lib.Mutex.mutex@tok))
  :named token_correspondence_Pulse.Lib.Mutex.mutex@tok))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
     (HasType
      (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x2 @x3 @u0 @u1)))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
  :named typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasType @x2 (Tm_type @u0))
     (HasType
      (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2)
      (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u1 @u0 @x2)))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid typing_Pulse.Class.PtsTo.pts_to))
  :named typing_Pulse.Class.PtsTo.pts_to))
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
;;; Fact-ids: Name Pulse.Lib.Box.has_pts_to_box; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(45,9-45,23); use=Pulse.Lib.Box.fsti(45,9-45,23)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType
      (Pulse.Lib.Box.has_pts_to_box @x0)
      (Pulse.Class.PtsTo.has_pts_to U_zero U_zero (Pulse.Lib.Box.box @x0) @x0)))
    :pattern ((Pulse.Lib.Box.has_pts_to_box @x0))
    :qid typing_Pulse.Lib.Box.has_pts_to_box))
  :named typing_Pulse.Lib.Box.has_pts_to_box))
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
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,6-95,13); use=Pulse.Lib.Core.fsti(95,6-95,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.op_exists_Star))
  :named typing_Pulse.Lib.Core.op_exists_Star))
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
;;; Fact-ids: Name Pulse.Lib.Mutex.__proj__Mkmutex__item__l; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(33,2-33,3); use=Pulse.Lib.Mutex.fst(33,2-33,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Mutex.mutex @x0)))
     (HasType (Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x1) Pulse.Lib.SpinLock.lock))
    :pattern ((Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x1))
    :qid typing_Pulse.Lib.Mutex.__proj__Mkmutex__item__l))
  :named typing_Pulse.Lib.Mutex.__proj__Mkmutex__item__l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Mutex.__proj__Mkmutex__item__r; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-32,3); use=Pulse.Lib.Mutex.fst(32,2-32,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Mutex.mutex @x0)))
     (HasType (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x1) (Pulse.Lib.Box.box @x0)))
    :pattern ((Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x1))
    :qid typing_Pulse.Lib.Mutex.__proj__Mkmutex__item__r))
  :named typing_Pulse.Lib.Mutex.__proj__Mkmutex__item__r))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Mutex.lock_inv; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(38,4-38,12); use=Pulse.Lib.Mutex.fst(38,4-38,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Box.box @x0))
      (HasType @x2 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0)))
     (HasType (Pulse.Lib.Mutex.lock_inv @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Mutex.lock_inv @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Mutex.lock_inv))
  :named typing_Pulse.Lib.Mutex.lock_inv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock
(assert
 (! (HasType Pulse.Lib.SpinLock.lock (Tm_type U_zero)) :named typing_Pulse.Lib.SpinLock.lock))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_alive; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fsti(26,4-26,14); use=Pulse.Lib.SpinLock.fsti(26,4-26,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.SpinLock.lock)
      (HasType @x1 PulseCore.FractionalPermission.perm)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.SpinLock.lock_alive @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.SpinLock.lock_alive @x0 @x1 @x2))
    :qid typing_Pulse.Lib.SpinLock.lock_alive))
  :named typing_Pulse.Lib.SpinLock.lock_alive))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
; typing_Tm_abs_4c5e7388d1900855919a0f5cff61ffd1
;;; Fact-ids: Name Pulse.Lib.Mutex.lock_inv; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(39,13-39,30); use=Pulse.Lib.Mutex.fst(39,13-39,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 @x0 @x1 @x2)
     (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
    :pattern ((Tm_abs_4c5e7388d1900855919a0f5cff61ffd1 @x0 @x1 @x2))
    :qid typing_Tm_abs_4c5e7388d1900855919a0f5cff61ffd1))
  :named typing_Tm_abs_4c5e7388d1900855919a0f5cff61ffd1))
; typing_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,0-17,1); use=Pulse.Class.PtsTo.fst(14,0-17,1)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u0 @u1 @x2)
     (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u0 @u1 @x2))
    :pattern ((Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u0 @u1 @x2))
    :qid typing_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
  :named typing_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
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

(declare-fun Tm_refine_f159521480b05992c9e3936fb9556e7d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-69,14); use=Pulse.Lib.Mutex.fst(61,43-69,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f159521480b05992c9e3936fb9556e7d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f159521480b05992c9e3936fb9556e7d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f159521480b05992c9e3936fb9556e7d))
  :named refinement_kinding_Tm_refine_f159521480b05992c9e3936fb9556e7d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-69,14); use=Pulse.Lib.Mutex.fst(61,43-69,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f159521480b05992c9e3936fb9556e7d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Mutex.fst(31,5-69,14); use=Pulse.Lib.Mutex.fst(61,43-69,14)
      (= @x2 (Pulse.Lib.Mutex.Mkmutex @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f159521480b05992c9e3936fb9556e7d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f159521480b05992c9e3936fb9556e7d))
  :named refinement_interpretation_Tm_refine_f159521480b05992c9e3936fb9556e7d))
; haseq for Tm_refine_f159521480b05992c9e3936fb9556e7d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(31,5-69,14); use=Pulse.Lib.Mutex.fst(61,43-69,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f159521480b05992c9e3936fb9556e7d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f159521480b05992c9e3936fb9556e7d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f159521480b05992c9e3936fb9556e7d))
  :named haseqTm_refine_f159521480b05992c9e3936fb9556e7d))
; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (x: a)
;   (r: Pulse.Lib.Box.box a)
;   (l: Pulse.Lib.SpinLock.lock)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.squash (m == Pulse.Lib.Mutex.Mkmutex r l)).
;   Pulse.Lib.SpinLock.lock_alive l (Pulse.Lib.Mutex.lock_inv r v) ==
;   Pulse.Lib.SpinLock.lock_alive m.l (Pulse.Lib.Mutex.lock_inv m.r v)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.new_mutex] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 @x0)
       (HasType @x3 (Pulse.Lib.Box.box @x0))
       (HasType @x4 Pulse.Lib.SpinLock.lock)
       (HasType @x5 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x6 (Tm_refine_f159521480b05992c9e3936fb9556e7d @x5 @x0 @x3 @x4)))
      ;; def=Pulse.Lib.Mutex.fst(70,11-71,21); use=Pulse.Lib.Mutex.fst(70,11-71,21)
      (or
       label_1
       ;; def=Pulse.Lib.Mutex.fst(70,11-71,21); use=Pulse.Lib.Mutex.fst(70,11-71,21)
       (=
        (Pulse.Lib.SpinLock.lock_alive @x4 (BoxReal 1.0) (Pulse.Lib.Mutex.lock_inv @x0 @x3 @x1))
        (Pulse.Lib.SpinLock.lock_alive
         (Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x5)
         (BoxReal 1.0)
         (Pulse.Lib.Mutex.lock_inv @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x5) @x1)))))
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

; QUERY ID: (Pulse.Lib.Mutex.new_mutex, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun Pulse.Lib.Box.box_to_ref (Term Term) Term)
(declare-fun Pulse.Lib.Reference.is_full_ref (Universe Term Term) Term)
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
;;; Fact-ids: Name Pulse.Lib.Box.box_to_ref; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(93,4-93,14); use=Pulse.Lib.Box.fsti(93,4-93,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Box.box @x0)))
     (HasType (Pulse.Lib.Box.box_to_ref @x0 @x1) (Pulse.Lib.Reference.ref U_zero @x0)))
    :pattern ((Pulse.Lib.Box.box_to_ref @x0 @x1))
    :qid typing_Pulse.Lib.Box.box_to_ref))
  :named typing_Pulse.Lib.Box.box_to_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.is_full_ref; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(52,4-52,15); use=Pulse.Lib.Reference.fsti(52,4-52,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1)))
     (HasType (Pulse.Lib.Reference.is_full_ref @u0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.Reference.is_full_ref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Reference.is_full_ref))
  :named typing_Pulse.Lib.Reference.is_full_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.ref; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(28,4-28,7); use=Pulse.Lib.Reference.fsti(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Reference.ref @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Reference.ref @u0 @x1))
    :qid typing_Pulse.Lib.Reference.ref))
  :named typing_Pulse.Lib.Reference.ref))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit)
;   (_x6: FStar.Ghost.erased a)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref m.r))).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref m.r)
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(91,25-91,46): st
; @Pulse.Lib.Mutex.fst(91,25-91,46): Tm_ST
; @Pulse.Lib.Mutex.fst(91,25-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,25-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(91,25-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,25-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(90,2-90,17): check_assert
; @Pulse.Lib.Mutex.fst(90,2-90,17): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(89,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(89,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(89,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(89,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(88,2-88,27): check_assert
; @Pulse.Lib.Mutex.fst(88,2-88,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(88,2-97,18): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.lock] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero @x0))
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          @x0
          (Pulse.Lib.Box.box_to_ref @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x3))))))
      ;; def=Pulse.Lib.Mutex.fst(82,55-91,46); use=Pulse.Lib.Mutex.fst(82,55-91,44)
      (or
       label_1
       ;; def=Pulse.Lib.Mutex.fst(82,55-91,46); use=Pulse.Lib.Mutex.fst(82,55-91,44)
       (Valid
        ;; def=Pulse.Lib.Mutex.fst(82,55-91,46); use=Pulse.Lib.Mutex.fst(82,55-91,44)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         @x0
         (Pulse.Lib.Box.box_to_ref @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x3))))))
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

; QUERY ID: (Pulse.Lib.Mutex.lock, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit)
;   (_x6: FStar.Ghost.erased a)
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref m.r)))
;   (__: Prims.unit).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref m.r)
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(92,2-92,40): check_assert
; @Pulse.Lib.Mutex.fst(92,2-92,40): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(91,25-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,25-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(91,25-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,25-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(91,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(90,2-90,17): check_assert
; @Pulse.Lib.Mutex.fst(90,2-90,17): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(89,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(89,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(89,2-97,18): check_bind
; @Pulse.Lib.Mutex.fst(89,2-97,18): Tm_Bind
; @Pulse.Lib.Mutex.fst(88,2-88,27): check_assert
; @Pulse.Lib.Mutex.fst(88,2-88,27): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(88,2-97,18): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.lock] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero @x0))
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref
          U_zero
          @x0
          (Pulse.Lib.Box.box_to_ref @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x3)))))
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.Mutex.fst(32,2-92,34); use=Pulse.Lib.Mutex.fst(78,35-92,36)
      (or
       label_1
       ;; def=Pulse.Lib.Mutex.fst(32,2-92,34); use=Pulse.Lib.Mutex.fst(78,35-92,36)
       (Valid
        ;; def=Pulse.Lib.Mutex.fst(32,2-92,34); use=Pulse.Lib.Mutex.fst(78,35-92,36)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         @x0
         (Pulse.Lib.Box.box_to_ref @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x3))))))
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

; QUERY ID: (Pulse.Lib.Mutex.lock, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.Lib.Mutex.mutex_guard (Term) Term)
(declare-fun Pulse.Lib.Reference.pts_to (Universe Term Term Term Term) Term)
; Equation for Pulse.Lib.Mutex.mutex_guard
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex_guard; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(36,4-36,15); use=Pulse.Lib.Mutex.fst(36,4-36,15)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Mutex.mutex_guard @x0) (Pulse.Lib.Reference.ref U_zero @x0))
    :pattern ((Pulse.Lib.Mutex.mutex_guard @x0))
    :qid equation_Pulse.Lib.Mutex.mutex_guard))
  :named equation_Pulse.Lib.Mutex.mutex_guard))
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
; Lemma: Pulse.Lib.Reference.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Reference.pts_to_timeless; Namespace Pulse.Lib.Reference
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.Reference.fsti(46,10-46,36); use=Pulse.Lib.Reference.fsti(46,10-46,36)
     (Valid
      ;; def=Pulse.Lib.Reference.fsti(46,10-46,36); use=Pulse.Lib.Reference.fsti(46,10-46,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.Reference.pts_to_timeless))
  :named lemma_Pulse.Lib.Reference.pts_to_timeless))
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
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex_guard; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(36,4-36,15); use=Pulse.Lib.Mutex.fst(36,4-36,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.Lib.Mutex.mutex_guard @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Mutex.mutex_guard @x0))
    :qid typing_Pulse.Lib.Mutex.mutex_guard))
  :named typing_Pulse.Lib.Mutex.mutex_guard))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.pts_to; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(35,4-35,10); use=Pulse.Lib.Reference.fsti(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Reference.pts_to))
  :named typing_Pulse.Lib.Reference.pts_to))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_803377af9c0971087c21d45854366006 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_803377af9c0971087c21d45854366006))
  :named refinement_kinding_Tm_refine_803377af9c0971087c21d45854366006))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_803377af9c0971087c21d45854366006 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
      (= @x2 (Pulse.Lib.Box.box_to_ref @x3 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x3 @x4)))
      ;; def=Pulse.Lib.Mutex.fst(102,76-108,12); use=Pulse.Lib.Mutex.fst(78,35-108,12)
      (Valid
       ;; def=Pulse.Lib.Mutex.fst(102,76-108,12); use=Pulse.Lib.Mutex.fst(78,35-108,12)
       (Pulse.Lib.Reference.is_full_ref U_zero @x3 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_803377af9c0971087c21d45854366006 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_803377af9c0971087c21d45854366006))
  :named refinement_interpretation_Tm_refine_803377af9c0971087c21d45854366006))
; haseq for Tm_refine_803377af9c0971087c21d45854366006
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2))))
    :qid haseqTm_refine_803377af9c0971087c21d45854366006))
  :named haseqTm_refine_803377af9c0971087c21d45854366006))
; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (mg: Pulse.Lib.Mutex.mutex_guard a)
;   (x: FStar.Ghost.erased a)
;   (__: Prims.squash (mg == Pulse.Lib.Box.box_to_ref m.r /\ Pulse.Lib.Reference.is_full_ref mg)).
;   Pulse.Lib.Reference.pts_to mg x == Pulse.Lib.Reference.pts_to (Pulse.Lib.Box.box_to_ref m.r) x
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.unlock] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 (Pulse.Lib.Mutex.mutex_guard @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero @x0))
       (HasType @x6 (Tm_refine_803377af9c0971087c21d45854366006 @x4 @x0 @x3)))
      ;; def=Pulse.Lib.Mutex.fst(109,36-109,44); use=Pulse.Lib.Mutex.fst(109,36-109,44)
      (or
       label_1
       ;; def=Pulse.Lib.Mutex.fst(109,36-109,44); use=Pulse.Lib.Mutex.fst(109,36-109,44)
       (=
        (Pulse.Lib.Reference.pts_to U_zero @x0 @x4 (BoxReal 1.0) (FStar.Ghost.reveal U_zero @x0 @x5))
        (Pulse.Lib.Reference.pts_to
         U_zero
         @x0
         (Pulse.Lib.Box.box_to_ref @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x3))
         (BoxReal 1.0)
         (FStar.Ghost.reveal U_zero @x0 @x5)))))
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

; QUERY ID: (Pulse.Lib.Mutex.unlock, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_803377af9c0971087c21d45854366006 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_803377af9c0971087c21d45854366006))
  :named refinement_kinding_Tm_refine_803377af9c0971087c21d45854366006))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_803377af9c0971087c21d45854366006 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
      (= @x2 (Pulse.Lib.Box.box_to_ref @x3 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x3 @x4)))
      ;; def=Pulse.Lib.Mutex.fst(102,76-108,12); use=Pulse.Lib.Mutex.fst(78,35-108,12)
      (Valid
       ;; def=Pulse.Lib.Mutex.fst(102,76-108,12); use=Pulse.Lib.Mutex.fst(78,35-108,12)
       (Pulse.Lib.Reference.is_full_ref U_zero @x3 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_803377af9c0971087c21d45854366006 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_803377af9c0971087c21d45854366006))
  :named refinement_interpretation_Tm_refine_803377af9c0971087c21d45854366006))
; haseq for Tm_refine_803377af9c0971087c21d45854366006
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(32,2-108,27); use=Pulse.Lib.Mutex.fst(36,22-108,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_803377af9c0971087c21d45854366006 @x0 @x1 @x2))))
    :qid haseqTm_refine_803377af9c0971087c21d45854366006))
  :named haseqTm_refine_803377af9c0971087c21d45854366006))
; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (mg: Pulse.Lib.Mutex.mutex_guard a)
;   (x: FStar.Ghost.erased a)
;   (__: Prims.squash (mg == Pulse.Lib.Box.box_to_ref m.r /\ Pulse.Lib.Reference.is_full_ref mg))
;   (__: Prims.unit).
;   Pulse.Lib.Reference.is_full_ref (Pulse.Lib.Box.box_to_ref m.r)
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(110,2-110,21): st
; @Pulse.Lib.Mutex.fst(110,2-110,21): Tm_ST
; @Pulse.Lib.Mutex.fst(110,2-113,26): check_bind
; @Pulse.Lib.Mutex.fst(110,2-113,26): Tm_Bind
; @Pulse.Lib.Mutex.fst(110,2-113,26): check_bind
; @Pulse.Lib.Mutex.fst(110,2-113,26): Tm_Bind
; @Pulse.Lib.Mutex.fst(109,2-109,66): check_bind
; @Pulse.Lib.Mutex.fst(109,2-109,66): Tm_Bind
; @Pulse.Lib.Mutex.fst(109,2-109,66): check_assert
; @Pulse.Lib.Mutex.fst(109,2-109,66): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(109,2-109,66): check_assert
; @Pulse.Lib.Mutex.fst(109,2-109,66): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(108,2-108,28): check_assert
; @Pulse.Lib.Mutex.fst(108,2-108,28): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(107,2-107,28): check_assert
; @Pulse.Lib.Mutex.fst(107,2-107,28): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(107,2-113,26): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.unlock] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 (Pulse.Lib.Mutex.mutex_guard @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero @x0))
       (HasType @x6 (Tm_refine_803377af9c0971087c21d45854366006 @x4 @x0 @x3))
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.Mutex.fst(102,57-110,21); use=Pulse.Lib.Mutex.fst(102,57-110,19)
      (or
       label_1
       ;; def=Pulse.Lib.Mutex.fst(102,57-110,21); use=Pulse.Lib.Mutex.fst(102,57-110,19)
       (Valid
        ;; def=Pulse.Lib.Mutex.fst(102,57-110,21); use=Pulse.Lib.Mutex.fst(102,57-110,19)
        (Pulse.Lib.Reference.is_full_ref
         U_zero
         @x0
         (Pulse.Lib.Box.box_to_ref @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x3))))))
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

; QUERY ID: (Pulse.Lib.Mutex.unlock, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxReal_proj_0 @x1) 0))
     (= (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal (/ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Slash_Dot))
  :named primitive_FStar.Real.op_Slash_Dot))
; refinement_interpretation
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,21-39,39); use=FStar.Real.fsti(39,21-39,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
      (not
       ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
       (= @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
    :qid refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
  :named refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; refinement kinding
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
     (HasType (FStar.Real.op_Slash_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Slash_Dot))
  :named typing_FStar.Real.op_Slash_Dot))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Mutex.fsti(83,10-84,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Mutex.fsti(80,0-84,37): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Mutex.mutex_live (Term Term Term Term) Term)
; Equation for Pulse.Lib.Mutex.mutex_live
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex_live; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(41,4-41,14); use=Pulse.Lib.Mutex.fst(41,4-41,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Mutex.mutex_live @x0 @x1 @x2 @x3)
     (Pulse.Lib.SpinLock.lock_alive
      (Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x1)
      @x2
      (Pulse.Lib.Mutex.lock_inv @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x1) @x3)))
    :pattern ((Pulse.Lib.Mutex.mutex_live @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Mutex.mutex_live))
  :named equation_Pulse.Lib.Mutex.mutex_live))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Mutex.mutex_live; Namespace Pulse.Lib.Mutex
(assert
 (! ;; def=Pulse.Lib.Mutex.fst(41,4-41,14); use=Pulse.Lib.Mutex.fst(41,4-41,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Mutex.mutex @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0)))
     (HasType (Pulse.Lib.Mutex.mutex_live @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Mutex.mutex_live @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Mutex.mutex_live))
  :named typing_Pulse.Lib.Mutex.mutex_live))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: (_: a -> Pulse.Lib.Core.slprop)).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (p: PulseCore.FractionalPermission.perm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (m: Pulse.Lib.Mutex.mutex a) (x: Prims.unit).
;         (* - Could not prove post-condition *)
;         p /. 2.0R >. 0.0R /\
;         (forall (return_val: PulseCore.FractionalPermission.perm).
;             return_val == p /. 2.0R ==>
;             (forall (any_result: Pulse.Lib.Core.slprop).
;                 Pulse.Lib.Mutex.mutex_live m v == any_result ==> p /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Mutex.share’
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
   ;; def=Pulse.Lib.Mutex.fsti(80,0-84,37); use=Pulse.Lib.Mutex.fsti(80,0-84,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Mutex.fsti(81,13-84,20); use=Pulse.Lib.Mutex.fsti(81,13-84,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
         ;; def=Pulse.Lib.Mutex.fsti(81,24-84,20); use=Pulse.Lib.Mutex.fsti(81,24-84,20)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Pulse.Lib.Mutex.fsti(81,41-84,20); use=Pulse.Lib.Mutex.fsti(81,41-84,20)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x3 (Pulse.Lib.Mutex.mutex @x0)) (HasType @x4 Prims.unit))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
               (and
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(83,27-83,29)
                (or
                 label_1
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(83,27-83,29)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(83,27-83,29)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
                   (BoxReal 0.0))))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 PulseCore.FractionalPermission.perm)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
                    (= @x5 (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Pulse.Lib.Core.slprop)
                       ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
                       (=
                        (Pulse.Lib.Mutex.mutex_live
                         @x0
                         @x3
                         (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
                         @x1)
                        @x6))
                      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(84,27-84,29)
                      (or
                       label_2
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
                       (Valid
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(83,10-84,20)
                        (FStar.Real.op_Greater_Dot
                         (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
                         (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(121,10-122,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Mutex.fst(124,2-127,37): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.share] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(126,8-126,18): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Mutex.fst(126,2-126,36): check_assert
; @Pulse.Lib.Mutex.fst(126,2-126,36): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(125,2-127,37): check_bind
; @Pulse.Lib.Mutex.fst(125,2-127,37): Tm_Bind
; @Pulse.Lib.Mutex.fst(125,2-127,37): check_bind
; @Pulse.Lib.Mutex.fst(125,2-127,37): Tm_Bind
; @Pulse.Lib.Mutex.fst(124,2-124,28): check_assert
; @Pulse.Lib.Mutex.fst(124,2-124,28): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(124,2-127,37): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.share] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Mutex.fsti(91,10-91,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Mutex.fsti(87,0-91,36): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x2 @x3) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: (_: a -> Pulse.Lib.Core.slprop)).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (p1: PulseCore.FractionalPermission.perm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (p2: PulseCore.FractionalPermission.perm).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (m: Pulse.Lib.Mutex.mutex a) (x: Prims.unit).
;           (* - Could not prove post-condition *) p1 +. p2 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Mutex.gather’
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
   ;; def=Pulse.Lib.Mutex.fsti(87,0-91,36); use=Pulse.Lib.Mutex.fsti(87,0-91,36)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Mutex.fsti(88,14-91,20); use=Pulse.Lib.Mutex.fsti(88,14-91,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
         ;; def=Pulse.Lib.Mutex.fsti(88,25-91,20); use=Pulse.Lib.Mutex.fsti(88,25-91,20)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Pulse.Lib.Mutex.fsti(88,47-91,20); use=Pulse.Lib.Mutex.fsti(88,47-91,20)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 PulseCore.FractionalPermission.perm)
               ;; def=Pulse.Lib.Mutex.fsti(88,47-91,20); use=Pulse.Lib.Mutex.fsti(88,47-91,20)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and (HasType @x4 (Pulse.Lib.Mutex.mutex @x0)) (HasType @x5 Prims.unit))
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(91,28-91,30)
                  (or
                   label_1
                   ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(91,10-91,20)
                   (Valid
                    ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Mutex.fsti(91,10-91,20)
                    (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x2 @x3) (BoxReal 0.0)))))
                 :qid @query.4)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Mutex.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(136,10-136,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Mutex.fst(138,2-141,35): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.gather] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x2 @x3) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Mutex.fst(141,8-141,18): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Mutex.fst(141,2-141,35): check_assert
; @Pulse.Lib.Mutex.fst(141,2-141,35): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(140,2-141,35): check_bind
; @Pulse.Lib.Mutex.fst(140,2-141,35): Tm_Bind
; @Pulse.Lib.Mutex.fst(140,2-141,35): check_bind
; @Pulse.Lib.Mutex.fst(140,2-141,35): Tm_Bind
; @Pulse.Lib.Mutex.fst(139,2-139,29): check_assert
; @Pulse.Lib.Mutex.fst(139,2-139,29): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(138,2-138,29): check_assert
; @Pulse.Lib.Mutex.fst(138,2-138,29): Tm_ProofHintWithBinders
; @Pulse.Lib.Mutex.fst(138,2-141,35): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.gather] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x2 @x3) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Mutex.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0)
;   (v: (_: a -> Pulse.Lib.Core.slprop))
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (m: Pulse.Lib.Mutex.mutex a)
;   (__: Prims.unit).
;   p2 +. p1 >. 0.0R /\
;   Pulse.Lib.SpinLock.lock_alive m.l (Pulse.Lib.Mutex.lock_inv m.r v) ==
;   Pulse.Lib.SpinLock.lock_alive m.l (Pulse.Lib.Mutex.lock_inv m.r v)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Mutex.gather] (...)’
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
       (HasType @x1 (Tm_arrow_76ed604fe76ef0352f298783e25137b6 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Pulse.Lib.Mutex.mutex @x0))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.Mutex.fst(32,2-141,34); use=Pulse.Lib.Mutex.fst(41,27-141,34)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x2) (BoxReal 0.0))))
       ;; def=Pulse.Lib.Mutex.fst(32,2-141,34); use=Pulse.Lib.Mutex.fst(41,27-141,34)
       (or
        label_2
        ;; def=Pulse.Lib.Mutex.fst(32,2-141,34); use=Pulse.Lib.Mutex.fst(41,27-141,34)
        (=
         (Pulse.Lib.SpinLock.lock_alive
          (Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x4)
          (FStar.Real.op_Plus_Dot @x3 @x2)
          (Pulse.Lib.Mutex.lock_inv @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x4) @x1))
         (Pulse.Lib.SpinLock.lock_alive
          (Pulse.Lib.Mutex.__proj__Mkmutex__item__l @x0 @x4)
          (FStar.Real.op_Plus_Dot @x2 @x3)
          (Pulse.Lib.Mutex.lock_inv @x0 (Pulse.Lib.Mutex.__proj__Mkmutex__item__r @x0 @x4) @x1))))))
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

; QUERY ID: (Pulse.Lib.Mutex.gather, 4)
; STATUS: unsat
