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

(declare-fun FStar.Dyn.dyn () Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Preorder.preorder (Universe Term) Term)
(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun FStar.ReflexiveTransitiveClosure.binrel (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.closure (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.closure@tok (Universe) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.preorder (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.reflexive (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.transitive (Universe Term Term) Term)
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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Pulse.Lib.AnchoredReference.ref (Term Term Term) Term)
(declare-fun Pulse.Lib.Box.box (Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.slprop_ref () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.FractionalAnchoredPreorder.anchor_rel (Universe Term Term) Term)
(declare-fun Pulse.Lib.SpinLock.lock () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Claimed () Term)
; data constructor proxy: Pulse.Lib.Task.Claimed
(declare-fun Pulse.Lib.Task.Claimed@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Done () Term)
; data constructor proxy: Pulse.Lib.Task.Done
(declare-fun Pulse.Lib.Task.Done@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Mkhandle (Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mkhandle_@g_state (Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mkhandle_@state (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Task.Mkpool_st (Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mkpool_st_@g_runnable (Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mkpool_st_@lk (Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mkpool_st_@runnable (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Task.Mktask_t (Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mktask_t_@h (Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mktask_t_@post (Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mktask_t_@pre (Term) Term)
; Projector
(declare-fun Pulse.Lib.Task.Mktask_t_@thunk (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Task.Ready () Term)
; data constructor proxy: Pulse.Lib.Task.Ready
(declare-fun Pulse.Lib.Task.Ready@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Running () Term)
; data constructor proxy: Pulse.Lib.Task.Running
(declare-fun Pulse.Lib.Task.Running@tok () Term)
(declare-fun Pulse.Lib.Task.anchor_rel (Dummy_sort) Term)
; Constructor
(declare-fun Pulse.Lib.Task.handle () Term)
(declare-fun Pulse.Lib.Task.list_anchor (Universe Term) Term)
(declare-fun Pulse.Lib.Task.list_anchor@tok (Universe) Term)
(declare-fun Pulse.Lib.Task.list_extension (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Task.list_extension@tok (Universe) Term)
(declare-fun Pulse.Lib.Task.list_preorder (Universe Term) Term)
(declare-fun Pulse.Lib.Task.list_preorder@tok (Universe) Term)
(declare-fun Pulse.Lib.Task.p_st (Dummy_sort) Term)
(declare-fun Pulse.Lib.Task.pool () Term)
; Constructor
(declare-fun Pulse.Lib.Task.pool_st () Term)
; Constructor
(declare-fun Pulse.Lib.Task.task_state () Term)
; Constructor
(declare-fun Pulse.Lib.Task.task_t () Term)
(declare-fun Pulse.Lib.Task.v (Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_457b1e4cf85c49e713e780e847a8ed00 (Universe Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f () Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; x: task_state -> y: task_state -> prop
(declare-fun Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13 () Term)
; x: list _ -> y: list _ -> prop
(declare-fun Tm_arrow_251c1fdec224692fff6af38c6572ca81 (Universe Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; preorder (list a)
(declare-fun Tm_arrow_a350892fa8415fdb0b41880ebdab980b (Universe) Term)
; FRAP.anchor_rel list_preorder
(declare-fun Tm_arrow_cef7f21464c379cf2338f9c57ff9964c (Universe) Term)
; t0: list a -> t1: list a -> prop
(declare-fun Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed (Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; r: binrel a -> preorder a
(declare-fun Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 (Universe) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_459b1f1086a7961ef2d519a19216b700 (Universe Term Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 (Universe Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
(define-fun is-Pulse.Lib.Task.Claimed ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 120) (= __@x0 Pulse.Lib.Task.Claimed)))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Done ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 118) (= __@x0 Pulse.Lib.Task.Done)))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Mkhandle ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 151)
  (=
   __@x0
   (Pulse.Lib.Task.Mkhandle
    (Pulse.Lib.Task.Mkhandle_@state __@x0)
    (Pulse.Lib.Task.Mkhandle_@g_state __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Mkpool_st ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 345)
  (=
   __@x0
   (Pulse.Lib.Task.Mkpool_st
    (Pulse.Lib.Task.Mkpool_st_@runnable __@x0)
    (Pulse.Lib.Task.Mkpool_st_@g_runnable __@x0)
    (Pulse.Lib.Task.Mkpool_st_@lk __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Mktask_t ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 177)
  (=
   __@x0
   (Pulse.Lib.Task.Mktask_t
    (Pulse.Lib.Task.Mktask_t_@pre __@x0)
    (Pulse.Lib.Task.Mktask_t_@post __@x0)
    (Pulse.Lib.Task.Mktask_t_@h __@x0)
    (Pulse.Lib.Task.Mktask_t_@thunk __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Ready ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 114) (= __@x0 Pulse.Lib.Task.Ready)))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Running ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 116) (= __@x0 Pulse.Lib.Task.Running)))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder_mono_memP; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_29cd825ffdaad573aae0637acd666a9b))
  :named @kick_partial_app_29cd825ffdaad573aae0637acd666a9b))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Task.list_extension@tok @u0) @x1) @x2) @x3))
    :pattern ((Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_3a1ad170b74033f95c0dd926591d1287))
  :named @kick_partial_app_3a1ad170b74033f95c0dd926591d1287))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor_refl; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_anchor @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_anchor@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_anchor @u0 @x1))
    :qid @kick_partial_app_8c91c059e2115476cfb5361a8230a0c8))
  :named @kick_partial_app_8c91c059e2115476cfb5361a8230a0c8))
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_c3e901df4713c2129f91bb8b0035dddb))
  :named @kick_partial_app_c3e901df4713c2129f91bb8b0035dddb))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_f682dfc63c1ce126dd9cac77fa894eb0))
  :named @kick_partial_app_f682dfc63c1ce126dd9cac77fa894eb0))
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
; interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.ReflexiveTransitiveClosure.preorder @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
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
; interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
     (and
      ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Pulse.Lib.Task.task_state) (HasType @x2 Pulse.Lib.Task.task_state))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Lib.Task.task_state) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
; interpretation_Tm_arrow_251c1fdec224692fff6af38c6572ca81
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(211,28-211,36); use=Pulse.Lib.Task.fst(214,18-214,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_251c1fdec224692fff6af38c6572ca81 @u1 @x2))
     (and
      ;; def=Pulse.Lib.Task.fst(211,28-211,36); use=Pulse.Lib.Task.fst(214,18-214,33)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Prims.list @u1 @x2)) (HasType @x4 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_251c1fdec224692fff6af38c6572ca81.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Task.fst(211,28-211,36); use=Pulse.Lib.Task.fst(214,18-214,33)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_251c1fdec224692fff6af38c6572ca81.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_251c1fdec224692fff6af38c6572ca81 @u1 @x2)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_251c1fdec224692fff6af38c6572ca81))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_251c1fdec224692fff6af38c6572ca81))
; interpretation_Tm_arrow_a350892fa8415fdb0b41880ebdab980b
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Prims.fst(576,14-576,18); use=Pulse.Lib.Task.fst(210,19-211,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a350892fa8415fdb0b41880ebdab980b @u1))
     (and
      ;; def=Prims.fst(576,14-576,18); use=Pulse.Lib.Task.fst(210,19-211,36)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (FStar.Preorder.preorder @u1 (Prims.list @u1 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_a350892fa8415fdb0b41880ebdab980b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a350892fa8415fdb0b41880ebdab980b @u1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_a350892fa8415fdb0b41880ebdab980b))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_a350892fa8415fdb0b41880ebdab980b))
; interpretation_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Prims.fst(576,14-576,18); use=Pulse.Lib.Task.fst(214,18-214,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cef7f21464c379cf2338f9c57ff9964c @u1))
     (and
      ;; def=Prims.fst(576,14-576,18); use=Pulse.Lib.Task.fst(214,18-214,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel
           @u1
           (Prims.list @u1 @x2)
           (Pulse.Lib.Task.list_preorder @u1 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cef7f21464c379cf2338f9c57ff9964c @u1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c))
; interpretation_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,31-205,37); use=Pulse.Lib.Task.fst(205,20-206,8)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed @u1))
     (and
      ;; def=Pulse.Lib.Task.fst(205,31-205,37); use=Pulse.Lib.Task.fst(205,20-206,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Task.fst(205,31-205,37); use=Pulse.Lib.Task.fst(205,20-206,8)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed.2))
      ;; def=Pulse.Lib.Task.fst(205,31-205,37); use=Pulse.Lib.Task.fst(205,20-206,8)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed @u1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed))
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
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 120 (Term_constr_id Pulse.Lib.Task.Claimed))
  :named constructor_distinct_Pulse.Lib.Task.Claimed))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 118 (Term_constr_id Pulse.Lib.Task.Done)) :named constructor_distinct_Pulse.Lib.Task.Done))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 151 (Term_constr_id (Pulse.Lib.Task.Mkhandle @x0 @x1)))
    :pattern ((Pulse.Lib.Task.Mkhandle @x0 @x1))
    :qid constructor_distinct_Pulse.Lib.Task.Mkhandle))
  :named constructor_distinct_Pulse.Lib.Task.Mkhandle))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 345 (Term_constr_id (Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Lib.Task.Mkpool_st))
  :named constructor_distinct_Pulse.Lib.Task.Mkpool_st))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 177 (Term_constr_id (Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Lib.Task.Mktask_t))
  :named constructor_distinct_Pulse.Lib.Task.Mktask_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 114 (Term_constr_id Pulse.Lib.Task.Ready)) :named constructor_distinct_Pulse.Lib.Task.Ready))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 116 (Term_constr_id Pulse.Lib.Task.Running))
  :named constructor_distinct_Pulse.Lib.Task.Running))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! (= 145 (Term_constr_id Pulse.Lib.Task.handle)) :named constructor_distinct_Pulse.Lib.Task.handle))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! (= 339 (Term_constr_id Pulse.Lib.Task.pool_st))
  :named constructor_distinct_Pulse.Lib.Task.pool_st))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 108 (Term_constr_id Pulse.Lib.Task.task_state))
  :named constructor_distinct_Pulse.Lib.Task.task_state))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! (= 171 (Term_constr_id Pulse.Lib.Task.task_t)) :named constructor_distinct_Pulse.Lib.Task.task_t))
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
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkhandle @x1 @x2) Pulse.Lib.Task.handle)
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box Pulse.Lib.Task.task_state))
      (HasTypeFuel
       @u0
       @x2
       (Pulse.Lib.AnchoredReference.ref
        Pulse.Lib.Task.task_state
        (Pulse.Lib.Task.p_st Dummy_value)
        (Pulse.Lib.Task.anchor_rel Dummy_value)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkhandle @x1 @x2) Pulse.Lib.Task.handle))
    :qid data_elim_Pulse.Lib.Task.Mkhandle))
  :named data_elim_Pulse.Lib.Task.Mkhandle))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3) Pulse.Lib.Task.pool_st)
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
      (HasTypeFuel
       @u0
       @x2
       (Pulse.Lib.AnchoredReference.ref
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)))
      (HasTypeFuel @u0 @x3 Pulse.Lib.SpinLock.lock)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3) Pulse.Lib.Task.pool_st))
    :qid data_elim_Pulse.Lib.Task.Mkpool_st))
  :named data_elim_Pulse.Lib.Task.Mkpool_st))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4) Pulse.Lib.Task.task_t)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.slprop_ref)
      (HasTypeFuel @u0 @x2 Pulse.Lib.Core.slprop_ref)
      (HasTypeFuel @u0 @x3 Pulse.Lib.Task.handle)
      (HasTypeFuel @u0 @x4 FStar.Dyn.dyn)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4) Pulse.Lib.Task.task_t))
    :qid data_elim_Pulse.Lib.Task.Mktask_t))
  :named data_elim_Pulse.Lib.Task.Mktask_t))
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
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(42,4-42,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Claimed Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Claimed Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Claimed@tok))
  :named data_typing_intro_Pulse.Lib.Task.Claimed@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(41,4-41,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Done Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Done Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Done@tok))
  :named data_typing_intro_Pulse.Lib.Task.Done@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box Pulse.Lib.Task.task_state))
      (HasTypeFuel
       @u0
       @x2
       (Pulse.Lib.AnchoredReference.ref
        Pulse.Lib.Task.task_state
        (Pulse.Lib.Task.p_st Dummy_value)
        (Pulse.Lib.Task.anchor_rel Dummy_value))))
     (HasTypeFuel @u0 (Pulse.Lib.Task.Mkhandle @x1 @x2) Pulse.Lib.Task.handle))
    :pattern ((HasTypeFuel @u0 (Pulse.Lib.Task.Mkhandle @x1 @x2) Pulse.Lib.Task.handle))
    :qid data_typing_intro_Pulse.Lib.Task.Mkhandle@tok))
  :named data_typing_intro_Pulse.Lib.Task.Mkhandle@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
      (HasTypeFuel
       @u0
       @x2
       (Pulse.Lib.AnchoredReference.ref
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)))
      (HasTypeFuel @u0 @x3 Pulse.Lib.SpinLock.lock))
     (HasTypeFuel @u0 (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3) Pulse.Lib.Task.pool_st))
    :pattern ((HasTypeFuel @u0 (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3) Pulse.Lib.Task.pool_st))
    :qid data_typing_intro_Pulse.Lib.Task.Mkpool_st@tok))
  :named data_typing_intro_Pulse.Lib.Task.Mkpool_st@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.slprop_ref)
      (HasTypeFuel @u0 @x2 Pulse.Lib.Core.slprop_ref)
      (HasTypeFuel @u0 @x3 Pulse.Lib.Task.handle)
      (HasTypeFuel @u0 @x4 FStar.Dyn.dyn))
     (HasTypeFuel @u0 (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4) Pulse.Lib.Task.task_t))
    :pattern ((HasTypeFuel @u0 (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4) Pulse.Lib.Task.task_t))
    :qid data_typing_intro_Pulse.Lib.Task.Mktask_t@tok))
  :named data_typing_intro_Pulse.Lib.Task.Mktask_t@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(39,4-39,9); use=Pulse.Lib.Task.fst(39,4-39,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Ready Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Ready Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Ready@tok))
  :named data_typing_intro_Pulse.Lib.Task.Ready@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(40,4-40,11); use=Pulse.Lib.Task.fst(40,4-40,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Running Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Running Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Running@tok))
  :named data_typing_intro_Pulse.Lib.Task.Running@tok))
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.preorder_rel @u0 @x1 @x2)
     (Prims.l_and (FStar.Preorder.reflexive @u0 @x1 @x2) (FStar.Preorder.transitive @u0 @x1 @x2)))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.preorder_rel))
  :named defn_equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.reflexive))
  :named defn_equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.transitive))
  :named defn_equation_FStar.Preorder.transitive))
; Equation for FStar.ReflexiveTransitiveClosure.preorder_rel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2)
     (Prims.l_and
      (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2)
      (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
; Equation for FStar.ReflexiveTransitiveClosure.reflexive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.reflexive))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.reflexive))
; Equation for FStar.ReflexiveTransitiveClosure.transitive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.transitive))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.transitive))
; Equation for Pulse.Lib.Task.list_extension
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,4-205,18); use=Pulse.Lib.Task.fst(205,4-205,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3)
     (Prims.l_and
      (Prims.b2t (Prims.uu___is_Cons @u0 @x1 @x3))
      (Prims.eq2 @u0 (Prims.list @u0 @x1) @x2 (FStar.List.Tot.Base.tail @u0 @x1 @x3))))
    :pattern ((Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
    :qid defn_equation_Pulse.Lib.Task.list_extension))
  :named defn_equation_Pulse.Lib.Task.list_extension))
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
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Claimed@tok Pulse.Lib.Task.Claimed)
  :named equality_tok_Pulse.Lib.Task.Claimed@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Done@tok Pulse.Lib.Task.Done) :named equality_tok_Pulse.Lib.Task.Done@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Ready@tok Pulse.Lib.Task.Ready) :named equality_tok_Pulse.Lib.Task.Ready@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Running@tok Pulse.Lib.Task.Running)
  :named equality_tok_Pulse.Lib.Task.Running@tok))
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
; Equation for FStar.Preorder.preorder
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.preorder @u0 @x1) (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid equation_FStar.Preorder.preorder))
  :named equation_FStar.Preorder.preorder))
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(31,2-31,33); use=FStar.Preorder.fst(31,2-31,33)
     (and
      ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
      (Valid
       ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
       (FStar.Preorder.reflexive @u0 @x1 @x2))
      ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
      (Valid
       ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
       (FStar.Preorder.transitive @u0 @x1 @x2))))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.Preorder.preorder_rel))
  :named equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.reflexive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.Preorder.reflexive.1)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.reflexive))
  :named equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.transitive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.Preorder.transitive.1)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.transitive))
  :named equation_FStar.Preorder.transitive))
; Equation for FStar.ReflexiveTransitiveClosure.binrel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10); use=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
    :qid equation_FStar.ReflexiveTransitiveClosure.binrel))
  :named equation_FStar.ReflexiveTransitiveClosure.binrel))
; Equation for FStar.ReflexiveTransitiveClosure.preorder
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13); use=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1)
     (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder @u0 @x1))
    :qid equation_FStar.ReflexiveTransitiveClosure.preorder))
  :named equation_FStar.ReflexiveTransitiveClosure.preorder))
; Equation for FStar.ReflexiveTransitiveClosure.preorder_rel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,33)
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15)
       (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33)
       (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
; Equation for FStar.ReflexiveTransitiveClosure.reflexive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.ReflexiveTransitiveClosure.reflexive.1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.reflexive))
  :named equation_FStar.ReflexiveTransitiveClosure.reflexive))
; Equation for FStar.ReflexiveTransitiveClosure.transitive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.ReflexiveTransitiveClosure.transitive.1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.transitive))
  :named equation_FStar.ReflexiveTransitiveClosure.transitive))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.FractionalAnchoredPreorder.anchor_rel
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14); use=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2)
     (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2))
    :qid equation_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
  :named equation_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
; Equation for Pulse.Lib.Task.anchor_rel
;;; Fact-ids: Name Pulse.Lib.Task.anchor_rel; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(58,4-58,14); use=Pulse.Lib.Task.fst(58,4-58,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x1)
     (let
       ((@lb2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          Pulse.Lib.Task.task_state
          Pulse.Lib.Task.task_state
          @x0
          @x1)))
      (ite
       (and
        (is-Pulse.Lib.Task.Ready (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (is-Pulse.Lib.Task.Claimed (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
       Prims.l_False
       (ApplyTT
        (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))))
    :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x1))
    :qid equation_Pulse.Lib.Task.anchor_rel))
  :named equation_Pulse.Lib.Task.anchor_rel))
; Equation for Pulse.Lib.Task.list_anchor
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(214,4-214,15); use=Pulse.Lib.Task.fst(214,4-214,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_anchor @u0 @x1) (Tm_abs_457b1e4cf85c49e713e780e847a8ed00 @u0 @x1))
    :pattern ((Pulse.Lib.Task.list_anchor @u0 @x1))
    :qid equation_Pulse.Lib.Task.list_anchor))
  :named equation_Pulse.Lib.Task.list_anchor))
; Equation for Pulse.Lib.Task.list_extension
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,4-205,18); use=Pulse.Lib.Task.fst(205,4-205,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
     ;; def=Pulse.Lib.Task.fst(207,4-207,38); use=Pulse.Lib.Task.fst(207,4-207,38)
     (and
      ;; def=Pulse.Lib.Task.fst(207,4-207,12); use=Pulse.Lib.Task.fst(207,4-207,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u0 @x1 @x3))
      ;; def=Pulse.Lib.Task.fst(207,16-207,38); use=Pulse.Lib.Task.fst(207,16-207,38)
      (= @x2 (FStar.List.Tot.Base.tail @u0 @x1 @x3))))
    :pattern ((Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Task.list_extension))
  :named equation_Pulse.Lib.Task.list_extension))
; Equation for Pulse.Lib.Task.list_preorder
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(210,4-210,17); use=Pulse.Lib.Task.fst(210,4-210,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.Task.list_preorder @u0 @x1)
     (FStar.ReflexiveTransitiveClosure.closure
      @u0
      (Prims.list @u0 @x1)
      (ApplyTT (Pulse.Lib.Task.list_extension@tok @u0) @x1)))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid equation_Pulse.Lib.Task.list_preorder))
  :named equation_Pulse.Lib.Task.list_preorder))
; Equation for Pulse.Lib.Task.p_st
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
     (Pulse.Lib.Task.p_st @u0)
     Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f)
    :pattern
     (;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
      (Pulse.Lib.Task.p_st @u0))
    :qid equation_Pulse.Lib.Task.p_st))
  :named equation_Pulse.Lib.Task.p_st))
; Equation for Pulse.Lib.Task.pool
;;; Fact-ids: Name Pulse.Lib.Task.pool; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.pool Pulse.Lib.Task.pool_st) :named equation_Pulse.Lib.Task.pool))
; Equation for Pulse.Lib.Task.v
;;; Fact-ids: Name Pulse.Lib.Task.v; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,4-49,5); use=Pulse.Lib.Task.fst(49,4-49,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.v @x0)
     (let ((@lb1 @x0))
      (ite
       (is-Pulse.Lib.Task.Ready @lb1)
       (BoxInt 0)
       (ite
        (is-Pulse.Lib.Task.Running @lb1)
        (BoxInt 1)
        (ite
         (is-Pulse.Lib.Task.Done @lb1)
         (BoxInt 2)
         (ite (is-Pulse.Lib.Task.Claimed @lb1) (BoxInt 3) Tm_unit))))))
    :pattern ((Pulse.Lib.Task.v @x0))
    :qid equation_Pulse.Lib.Task.v))
  :named equation_Pulse.Lib.Task.v))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Lib.Task.handle) (is-Pulse.Lib.Task.Mkhandle @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.Task.handle))
    :qid fuel_guarded_inversion_Pulse.Lib.Task.handle))
  :named fuel_guarded_inversion_Pulse.Lib.Task.handle))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Lib.Task.pool_st) (is-Pulse.Lib.Task.Mkpool_st @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.Task.pool_st))
    :qid fuel_guarded_inversion_Pulse.Lib.Task.pool_st))
  :named fuel_guarded_inversion_Pulse.Lib.Task.pool_st))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(38,5-38,15); use=Pulse.Lib.Task.fst(38,5-38,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Task.task_state)
     (or
      (is-Pulse.Lib.Task.Ready @x1)
      (is-Pulse.Lib.Task.Running @x1)
      (is-Pulse.Lib.Task.Done @x1)
      (is-Pulse.Lib.Task.Claimed @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Task.task_state))
    :qid fuel_guarded_inversion_Pulse.Lib.Task.task_state))
  :named fuel_guarded_inversion_Pulse.Lib.Task.task_state))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Lib.Task.task_t) (is-Pulse.Lib.Task.Mktask_t @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.Task.task_t))
    :qid fuel_guarded_inversion_Pulse.Lib.Task.task_t))
  :named fuel_guarded_inversion_Pulse.Lib.Task.task_t))
; function token typing
;;; Fact-ids: Name FStar.Dyn.dyn; Namespace FStar.Dyn
(assert
 (! (HasType FStar.Dyn.dyn (Tm_type U_zero)) :named function_token_typing_FStar.Dyn.dyn))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure.closure@tok @u0)
     (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure.closure))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure.closure))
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
;;; Fact-ids: Name Pulse.Lib.Core.slprop_ref; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.slprop_ref))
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
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(214,4-214,15); use=Pulse.Lib.Task.fst(214,4-214,15)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.Task.list_anchor@tok @u0) (Tm_arrow_cef7f21464c379cf2338f9c57ff9964c @u0))
    :pattern ((Pulse.Lib.Task.list_anchor@tok @u0))
    :qid function_token_typing_Pulse.Lib.Task.list_anchor))
  :named function_token_typing_Pulse.Lib.Task.list_anchor))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,4-205,18); use=Pulse.Lib.Task.fst(205,4-205,18)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Task.list_extension@tok @u0)
     (Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed @u0))
    :pattern ((Pulse.Lib.Task.list_extension@tok @u0))
    :qid function_token_typing_Pulse.Lib.Task.list_extension))
  :named function_token_typing_Pulse.Lib.Task.list_extension))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(210,4-210,17); use=Pulse.Lib.Task.fst(210,4-210,17)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Task.list_preorder@tok @u0)
     (Tm_arrow_a350892fa8415fdb0b41880ebdab980b @u0))
    :pattern ((Pulse.Lib.Task.list_preorder@tok @u0))
    :qid function_token_typing_Pulse.Lib.Task.list_preorder))
  :named function_token_typing_Pulse.Lib.Task.list_preorder))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Task.pool; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.pool (Tm_type U_zero)) :named function_token_typing_Pulse.Lib.Task.pool))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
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
; haseq for Tm_refine_459b1f1086a7961ef2d519a19216b700
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3); use=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2))))
    :qid haseqTm_refine_459b1f1086a7961ef2d519a19216b700))
  :named haseqTm_refine_459b1f1086a7961ef2d519a19216b700))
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
; haseq for Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Preorder.relation @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))))
    :qid haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
; haseq for Tm_refine_e2000d527e85ef172327a7b41ca3dfb5
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1))))
    :qid haseqTm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named haseqTm_refine_e2000d527e85ef172327a7b41ca3dfb5))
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
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; interpretation_Tm_abs_457b1e4cf85c49e713e780e847a8ed00
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(214,61-214,78); use=Pulse.Lib.Task.fst(214,61-214,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_457b1e4cf85c49e713e780e847a8ed00 @u2 @x3) @x0) @x1)
     (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u2) @x3) @x0) @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_457b1e4cf85c49e713e780e847a8ed00 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_457b1e4cf85c49e713e780e847a8ed00))
  :named interpretation_Tm_abs_457b1e4cf85c49e713e780e847a8ed00))
; interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,44-56,60); use=Pulse.Lib.Task.fst(56,44-56,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f @x0) @x1)
     (Prims.b2t (Prims.op_LessThanOrEqual (Pulse.Lib.Task.v @x0) (Pulse.Lib.Task.v @x1))))
    :pattern ((ApplyTT (ApplyTT Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f @x0) @x1))
    :qid interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
  :named interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
; interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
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
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.handle (Tm_type U_zero)) :named kinding_Pulse.Lib.Task.handle@tok))
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.pool_st (Tm_type U_zero)) :named kinding_Pulse.Lib.Task.pool_st@tok))
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.task_state (Tm_type U_zero))
  :named kinding_Pulse.Lib.Task.task_state@tok))
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.task_t (Tm_type U_zero)) :named kinding_Pulse.Lib.Task.task_t@tok))
; kinding_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! (HasType Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13 (Tm_type U_zero))
  :named kinding_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
; kinding_Tm_arrow_251c1fdec224692fff6af38c6572ca81
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(211,28-211,36); use=Pulse.Lib.Task.fst(214,18-214,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_251c1fdec224692fff6af38c6572ca81 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_251c1fdec224692fff6af38c6572ca81 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_251c1fdec224692fff6af38c6572ca81))
  :named kinding_Tm_arrow_251c1fdec224692fff6af38c6572ca81))
; kinding_Tm_arrow_a350892fa8415fdb0b41880ebdab980b
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Prims.fst(576,14-576,18); use=Pulse.Lib.Task.fst(210,19-211,36)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a350892fa8415fdb0b41880ebdab980b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_a350892fa8415fdb0b41880ebdab980b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_a350892fa8415fdb0b41880ebdab980b))
  :named kinding_Tm_arrow_a350892fa8415fdb0b41880ebdab980b))
; kinding_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Prims.fst(576,14-576,18); use=Pulse.Lib.Task.fst(214,18-214,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cef7f21464c379cf2338f9c57ff9964c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_cef7f21464c379cf2338f9c57ff9964c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c))
  :named kinding_Tm_arrow_cef7f21464c379cf2338f9c57ff9964c))
; kinding_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,31-205,37); use=Pulse.Lib.Task.fst(205,20-206,8)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed))
  :named kinding_Tm_arrow_ddddc744d54ab62de05edb7a6240e3ed))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
  :named kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2))))
    :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
  :named l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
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
; Lemma: FStar.ReflexiveTransitiveClosure.closure_step
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x2 @x3 @x1)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33)
     (Valid
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33)
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4))
    :qid lemma_FStar.ReflexiveTransitiveClosure.closure_step))
  :named lemma_FStar.ReflexiveTransitiveClosure.closure_step))
; Lemma: Pulse.Lib.Task.anchor_rel_refl
;;; Fact-ids: Name Pulse.Lib.Task.anchor_rel_refl; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(65,8-65,24)
     (Valid
      ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(65,8-65,24)
      (ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x0)))
    :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x0))
    :qid lemma_Pulse.Lib.Task.anchor_rel_refl))
  :named lemma_Pulse.Lib.Task.anchor_rel_refl))
; Lemma: Pulse.Lib.Task.list_anchor_refl
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor_refl; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
     ;; def=Pulse.Lib.Task.fst(216,8-216,25); use=Pulse.Lib.Task.fst(216,8-216,25)
     (Valid
      ;; def=Pulse.Lib.Task.fst(216,8-216,25); use=Pulse.Lib.Task.fst(216,8-216,25)
      (ApplyTT
       (ApplyTT (ApplyTT (Pulse.Lib.Task.list_anchor@tok U_zero) Pulse.Lib.Task.task_t) @x0)
       @x0)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Pulse.Lib.Task.list_anchor@tok U_zero) Pulse.Lib.Task.task_t) @x0)
       @x0))
    :qid lemma_Pulse.Lib.Task.list_anchor_refl))
  :named lemma_Pulse.Lib.Task.list_anchor_refl))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Task.Mkhandle_@g_state (Pulse.Lib.Task.Mkhandle @x0 @x1)) @x1)
    :pattern ((Pulse.Lib.Task.Mkhandle @x0 @x1))
    :qid projection_inverse_Pulse.Lib.Task.Mkhandle_@g_state))
  :named projection_inverse_Pulse.Lib.Task.Mkhandle_@g_state))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Task.Mkhandle_@state (Pulse.Lib.Task.Mkhandle @x0 @x1)) @x0)
    :pattern ((Pulse.Lib.Task.Mkhandle @x0 @x1))
    :qid projection_inverse_Pulse.Lib.Task.Mkhandle_@state))
  :named projection_inverse_Pulse.Lib.Task.Mkhandle_@state))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Task.Mkpool_st_@g_runnable (Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Task.Mkpool_st_@g_runnable))
  :named projection_inverse_Pulse.Lib.Task.Mkpool_st_@g_runnable))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Task.Mkpool_st_@lk (Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Task.Mkpool_st_@lk))
  :named projection_inverse_Pulse.Lib.Task.Mkpool_st_@lk))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Task.Mkpool_st_@runnable (Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Lib.Task.Mkpool_st @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Task.Mkpool_st_@runnable))
  :named projection_inverse_Pulse.Lib.Task.Mkpool_st_@runnable))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Task.Mktask_t_@h (Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3)) @x2)
    :pattern ((Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.Task.Mktask_t_@h))
  :named projection_inverse_Pulse.Lib.Task.Mktask_t_@h))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Task.Mktask_t_@post (Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3)) @x1)
    :pattern ((Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.Task.Mktask_t_@post))
  :named projection_inverse_Pulse.Lib.Task.Mktask_t_@post))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Task.Mktask_t_@pre (Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3)) @x0)
    :pattern ((Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.Task.Mktask_t_@pre))
  :named projection_inverse_Pulse.Lib.Task.Mktask_t_@pre))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Task.Mktask_t_@thunk (Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3)) @x3)
    :pattern ((Pulse.Lib.Task.Mktask_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.Task.Mktask_t_@thunk))
  :named projection_inverse_Pulse.Lib.Task.Mktask_t_@thunk))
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
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3); use=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,4-101,45); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,4-101,45)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x3)
          (HasType @x6 @x3)
          ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32)
          (Valid
           ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32)
           (ApplyTT (ApplyTT @x1 @x5) @x6)))
         ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44)
         (Valid
          ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44)
          (ApplyTT (ApplyTT @x4 @x5) @x6)))
        :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700.1))
      ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,4-102,81); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,4-102,81)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x3)
          (HasType @x6 @x3)
          ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30)
          (Valid
           ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30)
           (ApplyTT (ApplyTT @x1 @x5) @x6)))
         ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,36-102,80); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,36-102,80)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x3)
             ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52)
             (Valid
              ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52)
              (ApplyTT (ApplyTT @x4 @x5) @x7))
             ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61)
             (Valid
              ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61)
              (ApplyTT (ApplyTT @x4 @x7) @x6)))
            ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79)
            (Valid
             ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79)
             (ApplyTT (ApplyTT @x1 @x5) @x7)))
           :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700.3)))
        :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700.2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700))
  :named refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700))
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
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Preorder.relation @u2 @x3))
      ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
      (Valid
       ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
       (FStar.Preorder.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure.binrel @u2 @x3))
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73)
       (FStar.ReflexiveTransitiveClosure.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named refinement_interpretation_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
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
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3); use=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_459b1f1086a7961ef2d519a19216b700))
  :named refinement_kinding_Tm_refine_459b1f1086a7961ef2d519a19216b700))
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
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named refinement_kinding_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
;;; Fact-ids: Name Pulse.Lib.Task.handle; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkhandle; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(93,5-93,11); use=Pulse.Lib.Task.fst(93,5-93,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkhandle @x1 @x2) Pulse.Lib.Task.handle)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Lib.Task.Mkhandle @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (Pulse.Lib.Task.Mkhandle @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkhandle @x1 @x2) Pulse.Lib.Task.handle))
    :qid subterm_ordering_Pulse.Lib.Task.Mkhandle))
  :named subterm_ordering_Pulse.Lib.Task.Mkhandle))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Task.pool_st; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mkpool_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-244,12); use=Pulse.Lib.Task.fst(244,5-244,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3) Pulse.Lib.Task.pool_st)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mkpool_st @x1 @x2 @x3) Pulse.Lib.Task.pool_st))
    :qid subterm_ordering_Pulse.Lib.Task.Mkpool_st))
  :named subterm_ordering_Pulse.Lib.Task.Mkpool_st))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Task.task_t; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Mktask_t; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(104,5-104,11); use=Pulse.Lib.Task.fst(104,5-104,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4) Pulse.Lib.Task.task_t)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Task.Mktask_t @x1 @x2 @x3 @x4) Pulse.Lib.Task.task_t))
    :qid subterm_ordering_Pulse.Lib.Task.Mktask_t))
  :named subterm_ordering_Pulse.Lib.Task.Mktask_t))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2)
       (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
      :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure.1))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure.closure))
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
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(214,4-214,15); use=Pulse.Lib.Task.fst(214,4-214,15)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Task.fst(214,4-214,15); use=Pulse.Lib.Task.fst(214,4-214,15)
    (forall ((@x1 Term))
     (! (= (ApplyTT (Pulse.Lib.Task.list_anchor@tok @u0) @x1) (Pulse.Lib.Task.list_anchor @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.Task.list_anchor@tok @u0) @x1))
      :pattern ((Pulse.Lib.Task.list_anchor @u0 @x1))
      :qid token_correspondence_Pulse.Lib.Task.list_anchor.1))
    :pattern ((Pulse.Lib.Task.list_anchor@tok @u0))
    :qid token_correspondence_Pulse.Lib.Task.list_anchor))
  :named token_correspondence_Pulse.Lib.Task.list_anchor))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,4-205,18); use=Pulse.Lib.Task.fst(205,4-205,18)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Task.fst(205,4-205,18); use=Pulse.Lib.Task.fst(205,4-205,18)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Task.list_extension@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Task.list_extension@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Task.list_extension.1))
    :pattern ((Pulse.Lib.Task.list_extension@tok @u0))
    :qid token_correspondence_Pulse.Lib.Task.list_extension))
  :named token_correspondence_Pulse.Lib.Task.list_extension))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(210,4-210,17); use=Pulse.Lib.Task.fst(210,4-210,17)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Task.fst(210,4-210,17); use=Pulse.Lib.Task.fst(210,4-210,17)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1)
       (Pulse.Lib.Task.list_preorder @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
      :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
      :qid token_correspondence_Pulse.Lib.Task.list_preorder.1))
    :pattern ((Pulse.Lib.Task.list_preorder@tok @u0))
    :qid token_correspondence_Pulse.Lib.Task.list_preorder))
  :named token_correspondence_Pulse.Lib.Task.list_preorder))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Dyn.dyn; Namespace FStar.Dyn
(assert
 (! (HasType FStar.Dyn.dyn (Tm_type U_zero)) :named typing_FStar.Dyn.dyn))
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
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid typing_FStar.Preorder.preorder))
  :named typing_FStar.Preorder.preorder))
; free var typing
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.Preorder.preorder_rel))
  :named typing_FStar.Preorder.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.reflexive))
  :named typing_FStar.Preorder.reflexive))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
; free var typing
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.transitive))
  :named typing_FStar.Preorder.transitive))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10); use=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
    :qid typing_FStar.ReflexiveTransitiveClosure.binrel))
  :named typing_FStar.ReflexiveTransitiveClosure.binrel))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
      (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.closure))
  :named typing_FStar.ReflexiveTransitiveClosure.closure))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13); use=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder @u0 @x1))
    :qid typing_FStar.ReflexiveTransitiveClosure.preorder))
  :named typing_FStar.ReflexiveTransitiveClosure.preorder))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named typing_FStar.ReflexiveTransitiveClosure.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.reflexive))
  :named typing_FStar.ReflexiveTransitiveClosure.reflexive))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.transitive))
  :named typing_FStar.ReflexiveTransitiveClosure.transitive))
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
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.ref; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(28,4-28,7); use=Pulse.Lib.AnchoredReference.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1)))
     (HasType (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
    :qid typing_Pulse.Lib.AnchoredReference.ref))
  :named typing_Pulse.Lib.AnchoredReference.ref))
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
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop_ref; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop_ref (Tm_type U_zero)) :named typing_Pulse.Lib.Core.slprop_ref))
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
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14); use=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2))
    :qid typing_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
  :named typing_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock
(assert
 (! (HasType Pulse.Lib.SpinLock.lock (Tm_type U_zero)) :named typing_Pulse.Lib.SpinLock.lock))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.anchor_rel; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(58,4-58,14); use=Pulse.Lib.Task.fst(58,4-58,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.Task.anchor_rel @u0)
     (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel
      U_zero
      Pulse.Lib.Task.task_state
      (Pulse.Lib.Task.p_st Dummy_value)))
    :pattern ((Pulse.Lib.Task.anchor_rel @u0))
    :qid typing_Pulse.Lib.Task.anchor_rel))
  :named typing_Pulse.Lib.Task.anchor_rel))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(214,4-214,15); use=Pulse.Lib.Task.fst(214,4-214,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.Task.list_anchor @u0 @x1)
      (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel
       @u0
       (Prims.list @u0 @x1)
       (Pulse.Lib.Task.list_preorder @u0 @x1))))
    :pattern ((Pulse.Lib.Task.list_anchor @u0 @x1))
    :qid typing_Pulse.Lib.Task.list_anchor))
  :named typing_Pulse.Lib.Task.list_anchor))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.list_extension; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(205,4-205,18); use=Pulse.Lib.Task.fst(205,4-205,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.Task.list_extension @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Task.list_extension))
  :named typing_Pulse.Lib.Task.list_extension))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.list_preorder; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(210,4-210,17); use=Pulse.Lib.Task.fst(210,4-210,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.Task.list_preorder @u0 @x1)
      (FStar.Preorder.preorder @u0 (Prims.list @u0 @x1))))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid typing_Pulse.Lib.Task.list_preorder))
  :named typing_Pulse.Lib.Task.list_preorder))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Task.p_st @u0) (FStar.Preorder.preorder U_zero Pulse.Lib.Task.task_state))
    :pattern ((Pulse.Lib.Task.p_st @u0))
    :qid typing_Pulse.Lib.Task.p_st))
  :named typing_Pulse.Lib.Task.p_st))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.pool; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.pool (Tm_type U_zero)) :named typing_Pulse.Lib.Task.pool))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.v; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,4-49,5); use=Pulse.Lib.Task.fst(49,4-49,5)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.Lib.Task.task_state) (HasType (Pulse.Lib.Task.v @x0) Prims.int))
    :pattern ((Pulse.Lib.Task.v @x0))
    :qid typing_Pulse.Lib.Task.v))
  :named typing_Pulse.Lib.Task.v))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; typing_Tm_abs_457b1e4cf85c49e713e780e847a8ed00
;;; Fact-ids: Name Pulse.Lib.Task.list_anchor; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(214,61-214,78); use=Pulse.Lib.Task.fst(214,61-214,78)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_457b1e4cf85c49e713e780e847a8ed00 @u0 @x1)
     (Tm_arrow_251c1fdec224692fff6af38c6572ca81 @u0 @x1))
    :pattern ((Tm_abs_457b1e4cf85c49e713e780e847a8ed00 @u0 @x1))
    :qid typing_Tm_abs_457b1e4cf85c49e713e780e847a8ed00))
  :named typing_Tm_abs_457b1e4cf85c49e713e780e847a8ed00))
; typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2))
    :qid typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; typing_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! (HasType Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
  :named typing_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
; typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; typing_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Claimed@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Claimed@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Done@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Done@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Ready@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Ready@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Running@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Running@tok))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (f: PulseCore.FractionalPermission.perm)
;   (p: Pulse.Lib.Task.pool)
;   (topt: FStar.Pervasives.Native.option Pulse.Lib.Task.task_t)
;   (k: Prims.pure_post Prims.int).
;   (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(None? topt) /\ ~(Some? topt) ==> Prims.l_False
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.do_work_once] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Task.pool)
       (HasType @x2 (FStar.Pervasives.Native.option U_zero Pulse.Lib.Task.task_t))
       (HasType @x3 (Prims.pure_post U_zero Prims.int))
       ;; def=Prims.fst(368,29-368,90); use=Prims.fst(397,19-397,31)
       (forall ((@x4 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Prims.fst(397,19-397,31)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Prims.fst(397,19-397,31)
          (ApplyTT @x3 @x4))
         :pattern ((ApplyTT @x3 @x4))
         :qid @query.1))
       ;; def=Pulse.Lib.Task.fst(1224,8-1224,12); use=Pulse.Lib.Task.fst(1224,8-1224,12)
       (not
        ;; def=Pulse.Lib.Task.fst(1224,8-1224,12); use=Pulse.Lib.Task.fst(1224,8-1224,12)
        (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None U_zero Pulse.Lib.Task.task_t @x2)))
       ;; def=Pulse.Lib.Task.fst(1224,8-1224,12); use=Pulse.Lib.Task.fst(1224,8-1224,12)
       (not
        ;; def=Pulse.Lib.Task.fst(1224,8-1224,12); use=Pulse.Lib.Task.fst(1224,8-1224,12)
        (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some U_zero Pulse.Lib.Task.task_t @x2))))
      label_1)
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

; QUERY ID: (Pulse.Lib.Task.do_work_once, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= @x2 Tm_unit)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2)))
    :qid refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; haseq for Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0))))
    :qid haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
(declare-fun Tm_refine_6164d9b106667485d32a033534b8978a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
      (= @x2 (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2)))
    :qid refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
; haseq for Tm_refine_6164d9b106667485d32a033534b8978a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0))))
    :qid haseqTm_refine_6164d9b106667485d32a033534b8978a))
  :named haseqTm_refine_6164d9b106667485d32a033534b8978a))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (post: Pulse.Lib.Core.slprop)
;   (h: Pulse.Lib.Task.handle)
;   (f: PulseCore.FractionalPermission.perm)
;   (meas: Prims.unit)
;   (__: Prims.squash (meas == ()))
;   (__: Prims.bool)
;   (__: Prims.squash (__ == true)).
;   meas == ()
; Context: While encoding a query
; @dummy(0,0-0,0): check_intro_with_pure
; @Pulse.Lib.Task.fst(1257,9-1257,13): check_return
; @Pulse.Lib.Task.fst(1257,9-1257,13): Tm_Return
; @Pulse.Lib.Task.fst(1257,9-1257,13): check_while_condition
; @Pulse.Lib.Task.fst(1257,2-1262,3): while loop
; @Pulse.Lib.Task.fst(1257,2-1262,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Task.fst(1257,2-1263,17): check_bind
; @Pulse.Lib.Task.fst(1257,2-1263,17): Tm_Bind
; @Pulse.Lib.Task.fst(1257,2-1263,17): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.await_help] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Task.handle)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x4))
       (HasType @x6 Prims.bool)
       (HasType @x7 (Tm_refine_6164d9b106667485d32a033534b8978a @x6)))
      (or label_1 (= @x4 Tm_unit)))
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

; QUERY ID: (Pulse.Lib.Task.await_help, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= @x2 Tm_unit)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2)))
    :qid refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; haseq for Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0))))
    :qid haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
(declare-fun Tm_refine_6164d9b106667485d32a033534b8978a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
      (= @x2 (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2)))
    :qid refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
; haseq for Tm_refine_6164d9b106667485d32a033534b8978a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0))))
    :qid haseqTm_refine_6164d9b106667485d32a033534b8978a))
  :named haseqTm_refine_6164d9b106667485d32a033534b8978a))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (post: Pulse.Lib.Core.slprop)
;   (h: Pulse.Lib.Task.handle)
;   (f: PulseCore.FractionalPermission.perm)
;   (meas: Prims.unit)
;   (__: Prims.squash (meas == ()))
;   (__: Prims.bool)
;   (__: Prims.squash (__ == true)).
;   __ == true
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1257,9-1257,13): check_intro_with_pure
; @Pulse.Lib.Task.fst(1257,9-1257,13): check_return
; @Pulse.Lib.Task.fst(1257,9-1257,13): Tm_Return
; @Pulse.Lib.Task.fst(1257,9-1257,13): check_while_condition
; @Pulse.Lib.Task.fst(1257,2-1262,3): while loop
; @Pulse.Lib.Task.fst(1257,2-1262,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Task.fst(1257,2-1263,17): check_bind
; @Pulse.Lib.Task.fst(1257,2-1263,17): Tm_Bind
; @Pulse.Lib.Task.fst(1257,2-1263,17): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.await_help] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Task.handle)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x4))
       (HasType @x6 Prims.bool)
       (HasType @x7 (Tm_refine_6164d9b106667485d32a033534b8978a @x6)))
      ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(1257,9-1257,13); use=Pulse.Lib.Task.fst(1257,9-1257,13)
       (= @x6 (BoxBool true))))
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

; QUERY ID: (Pulse.Lib.Task.await_help, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(626,26-626,42); use=FStar.Pervasives.fsti(626,26-626,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff (HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647) false)
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
    :qid refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
  :named refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (HasType Tm_refine_f1ecc6ab6882a651504f328937700647 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1ecc6ab6882a651504f328937700647))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
  :named refinement_kinding_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x2))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= (FStar.Ghost.reveal U_zero Prims.unit @x2) Tm_unit)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x2)))
    :qid refinement_interpretation_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
  :named refinement_interpretation_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
; haseq for Tm_refine_311b4ffd4c8c0a4aa396bec45584e001
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0))))
    :qid haseqTm_refine_311b4ffd4c8c0a4aa396bec45584e001))
  :named haseqTm_refine_311b4ffd4c8c0a4aa396bec45584e001))

; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (post: Pulse.Lib.Core.slprop)
;   (h: Pulse.Lib.Task.handle)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit)
;   (___6: FStar.Ghost.erased Prims.unit)
;   (__: Prims.squash (___6 == ()))
;   (__: Prims.squash Prims.l_False).
;   Prims.l_False
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1263,2-1263,16): core_check_term_at_type
; @Pulse.Lib.Task.fst(1263,2-1263,16): st
; @Pulse.Lib.Task.fst(1263,2-1263,16): Tm_ST
; @Pulse.Lib.Task.fst(1263,2-1263,16): Tm_Return
; @Pulse.Lib.Task.fst(1257,2-1263,17): check_bind
; @Pulse.Lib.Task.fst(1257,2-1263,17): Tm_Bind
; @Pulse.Lib.Task.fst(1257,2-1263,17): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.await_help] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Task.handle)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero Prims.unit))
       (HasType @x6 (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x5))
       (HasType @x7 Tm_refine_f1ecc6ab6882a651504f328937700647))
      label_1)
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

; QUERY ID: (Pulse.Lib.Task.await_help, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Dyn.dyn_has_ty (Universe Term Term) Term)
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
(declare-fun Pulse.Lib.AnchoredReference.anchored (Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.AnchoredReference.pts_to (Term Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.AnchoredReference.snapshot (Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Box.has_pts_to_box (Term) Term)
(declare-fun Pulse.Lib.Box.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Box.pts_to@tok () Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Core.slprop_ref_pts_to (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_div (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Loc.process_of (Term) Term)
(declare-fun Pulse.Lib.Loc.process_of@tok () Term)
(declare-fun Pulse.Lib.Send.is_send (Term) Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mkhandle__item__g_state (Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mkhandle__item__state (Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mktask_t__item__h (Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mktask_t__item__post (Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mktask_t__item__pre (Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mktask_t__item__thunk (Term) Term)
(declare-fun Pulse.Lib.Task.all_state_pred (Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Task.all_state_pred.fuel_instrumented (Fuel Term) Term)
(declare-fun Pulse.Lib.Task.all_tasks_done (Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Task.all_tasks_done.fuel_instrumented (Fuel Term) Term)
(declare-fun Pulse.Lib.Task.handle_done (Term) Term)
(declare-fun Pulse.Lib.Task.is_send_tag (Term Term) Term)
(declare-fun Pulse.Lib.Task.ite (Term Term Term) Term)
(declare-fun Pulse.Lib.Task.state_pred (Term Term Term) Term)
(declare-fun Pulse.Lib.Task.state_res (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Task.task_done (Term) Term)
(declare-fun Pulse.Lib.Task.task_f (Term Term) Term)
(declare-fun Pulse.Lib.Task.task_thunk_typing (Term) Term)
(declare-fun Pulse.Lib.Task.task_thunk_typing_core (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Task.task_type (Term Term) Term)
(declare-fun Pulse.Lib.Task.unclaimed (Term) Term)
(declare-fun Pulse.Lib.Task.up (Term) Term)
(declare-fun Pulse.Lib.Task.uu___is_Running (Term) Term)
(declare-fun Tm_abs_1170e689117e8f3a73e0acaa8cffff73 (Term Term Term) Term)
(declare-fun Tm_abs_2177cc34e2d279afd14149989113927b (Term Term Term) Term)
(declare-fun Tm_abs_4e7ea32ef36afcf1062850844bfc139d (Term) Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
(declare-fun Tm_abs_7a38add9774353156d641569a1776524 (Term) Term)
(declare-fun Tm_abs_9529a96e97d1e8aeea35a053a245280b (Term) Term)
(declare-fun Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb (Term Term) Term)
(declare-fun Tm_abs_e93690ced62c2eda471edfd39a4cc46f (Term) Term)
(declare-fun Tm_abs_ec12bc18417078a2645a71ccf379856b (Term Term) Term)
; v_state: task_state -> slprop
(declare-fun Tm_arrow_03b71765abaab0e631c2f4b23a3124f5 () Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 (Universe Universe Term Term) Term)
; _: Pulse.Lib.Loc.loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; b: Prims.bool -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b () Term)
; _: loc_id -> loc_id
(declare-fun Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 () Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 (Universe Universe) Term)
; _: unit -> task_f pre post
(declare-fun Tm_arrow_467df73d4d06f2bbbc149f06ba04c766 (Term Term) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_52192ccf60b005b8beaea0609420ebda (Term Term Universe Universe) Term)
; [@@@ Pulse.Lib.Core.mkey]b: box a -> v: a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7670bae0352c407d829ca9817ff9c8db () Term)
; l: Pulse.Lib.Loc.loc_id -> l': Pulse.Lib.Loc.loc_id{g l == g l'}   -> ghost fn        requires Pulse.Lib.Core.on l p        ensures Pulse.Lib.Core.on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_9951c26a48dd045e26a4fece2070cb89 (Universe Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c41dce418778d7fc66e83f72373dc1fd (Universe Universe Term) Term)
; projectee: has_pts_to p r -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 (Universe Universe) Term)
; inst: is_send v -> slprop
(declare-fun Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a (Term) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c96d1222240cb642cd6be6c3fe727663 (Term Term Universe Universe) Term)
; p: slprop -> slprop
(declare-fun Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c () Term)
; _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_e725f15dd8917c70926d02c810bc8038 (Term Universe) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
(declare-fun Tm_refine_f8054487d11620960cfe08a12ee2a7a5 (Term Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(159,8-159,22); use=Pulse.Lib.Task.fst(159,8-159,22)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.all_state_pred @x0)
     (Pulse.Lib.Task.all_state_pred.fuel_instrumented MaxFuel @x0))
    :pattern ((Pulse.Lib.Task.all_state_pred @x0))
    :qid @fuel_correspondence_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Task.all_tasks_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(724,8-724,22); use=Pulse.Lib.Task.fst(724,8-724,22)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.all_tasks_done @x0)
     (Pulse.Lib.Task.all_tasks_done.fuel_instrumented MaxFuel @x0))
    :pattern ((Pulse.Lib.Task.all_tasks_done @x0))
    :qid @fuel_correspondence_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(159,8-159,22); use=Pulse.Lib.Task.fst(159,8-159,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (=
     (Pulse.Lib.Task.all_state_pred.fuel_instrumented (SFuel @u0) @x1)
     (Pulse.Lib.Task.all_state_pred.fuel_instrumented ZFuel @x1))
    :pattern ((Pulse.Lib.Task.all_state_pred.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Task.all_tasks_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(724,8-724,22); use=Pulse.Lib.Task.fst(724,8-724,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (=
     (Pulse.Lib.Task.all_tasks_done.fuel_instrumented (SFuel @u0) @x1)
     (Pulse.Lib.Task.all_tasks_done.fuel_instrumented ZFuel @x1))
    :pattern ((Pulse.Lib.Task.all_tasks_done.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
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
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Loc.process_of@tok))
  :named @kick_partial_app_b3742536a795040da18ba7fd36b7390d))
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
; interpretation_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c
;;; Fact-ids: Name Pulse.Lib.Core.later; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(589,14-589,30); use=Pulse.Lib.Core.fsti(589,14-589,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c)
     (and
      ;; def=Pulse.Lib.Core.fsti(589,14-589,30); use=Pulse.Lib.Core.fsti(589,14-589,30)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c))
; interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(460,15-527,30); use=Pulse.Lib.Core.fsti(527,16-527,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
     (and
      ;; def=Pulse.Lib.Core.fsti(460,15-527,30); use=Pulse.Lib.Core.fsti(527,16-527,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,17-22,33); use=Pulse.Lib.Loc.fsti(22,17-22,33)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62)
     (and
      ;; def=Pulse.Lib.Loc.fsti(22,17-22,33); use=Pulse.Lib.Loc.fsti(22,17-22,33)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Loc.loc_id)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Loc.loc_id))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Loc_interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
    :qid Pulse.Lib.Loc_interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
  :named Pulse.Lib.Loc_interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
; interpretation_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
;;; Fact-ids: Name Pulse.Lib.Primitives.cas; Namespace Pulse.Lib.Primitives
(assert
 (! ;; def=Pulse.Lib.Primitives.fsti(48,15-48,19); use=Pulse.Lib.Primitives.fsti(48,4-48,14)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
     (and
      ;; def=Pulse.Lib.Primitives.fsti(48,15-48,19); use=Pulse.Lib.Primitives.fsti(48,4-48,14)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.bool) (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Primitives_interpretation_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b))
    :qid Pulse.Lib.Primitives_interpretation_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b))
  :named Pulse.Lib.Primitives_interpretation_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b))
; interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x1))
     (and
      ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Pulse.Lib.Loc.loc_id) (HasType (ApplyTT @x0 @x2) @x1))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x1)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
; interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2))
     (and
      ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 Pulse.Lib.Loc.loc_id)
          (HasType @x4 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x3)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.on @x3 @x2)
           (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x4 @x2))))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 Pulse.Lib.Loc.loc_id) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
; interpretation_Tm_arrow_03b71765abaab0e631c2f4b23a3124f5
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(119,21-119,31); use=Pulse.Lib.Task.fst(119,2-119,31)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03b71765abaab0e631c2f4b23a3124f5)
     (and
      ;; def=Pulse.Lib.Task.fst(119,21-119,31); use=Pulse.Lib.Task.fst(119,2-119,31)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Task.task_state)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_03b71765abaab0e631c2f4b23a3124f5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03b71765abaab0e631c2f4b23a3124f5))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_03b71765abaab0e631c2f4b23a3124f5))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_03b71765abaab0e631c2f4b23a3124f5))
; interpretation_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766
;;; Fact-ids: Name Pulse.Lib.Task.task_type; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(129,2-129,25); use=Pulse.Lib.Task.fst(129,2-129,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_467df73d4d06f2bbbc149f06ba04c766 @x1 @x2))
     (and
      ;; def=Pulse.Lib.Task.fst(129,2-129,25); use=Pulse.Lib.Task.fst(129,2-129,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType (ApplyTT @x0 @x3) (Pulse.Lib.Task.task_f @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_467df73d4d06f2bbbc149f06ba04c766 @x1 @x2)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766))
; interpretation_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(98,25-98,34); use=Pulse.Lib.Task.fst(101,2-101,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(98,25-98,34); use=Pulse.Lib.Task.fst(101,2-101,9)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.Send.is_send @x1))
         (HasType (ApplyTT @x0 @x2) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a))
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
; Equation for Pulse.Lib.Task.handle_done
;;; Fact-ids: Name Pulse.Lib.Task.handle_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(715,4-715,15); use=Pulse.Lib.Task.fst(715,4-715,15)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.handle_done @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      Pulse.Lib.Task.task_state
      (Tm_abs_4e7ea32ef36afcf1062850844bfc139d @x0)))
    :pattern ((Pulse.Lib.Task.handle_done @x0))
    :qid defn_equation_Pulse.Lib.Task.handle_done))
  :named defn_equation_Pulse.Lib.Task.handle_done))
; Equation for Pulse.Lib.Task.state_pred
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(114,4-114,14); use=Pulse.Lib.Task.fst(114,4-114,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Task.state_pred @x0 @x1 @x2)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      Pulse.Lib.Task.task_state
      (Tm_abs_1170e689117e8f3a73e0acaa8cffff73 @x2 @x0 @x1)))
    :pattern ((Pulse.Lib.Task.state_pred @x0 @x1 @x2))
    :qid defn_equation_Pulse.Lib.Task.state_pred))
  :named defn_equation_Pulse.Lib.Task.state_pred))
; Equation for Pulse.Lib.Task.task_thunk_typing
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(137,4-137,21); use=Pulse.Lib.Task.fst(137,4-137,21)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.task_thunk_typing @x0)
     (Pulse.Lib.Core.op_exists_Star
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      Pulse.Lib.Core.slprop
      (Tm_abs_e93690ced62c2eda471edfd39a4cc46f @x0)))
    :pattern ((Pulse.Lib.Task.task_thunk_typing @x0))
    :qid defn_equation_Pulse.Lib.Task.task_thunk_typing))
  :named defn_equation_Pulse.Lib.Task.task_thunk_typing))
; Equation for Pulse.Lib.Task.up
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(100,4-100,6); use=Pulse.Lib.Task.fst(100,4-100,6)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.up @x0)
     (Pulse.Lib.Core.op_exists_Star
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      Pulse.Lib.Core.slprop
      (Tm_abs_7a38add9774353156d641569a1776524 @x0)))
    :pattern ((Pulse.Lib.Task.up @x0))
    :qid defn_equation_Pulse.Lib.Task.up))
  :named defn_equation_Pulse.Lib.Task.up))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Running; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(40,4-40,11); use=Pulse.Lib.Task.fst(40,4-40,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Running @x0) (BoxBool (is-Pulse.Lib.Task.Running @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Running @x0))
    :qid disc_equation_Pulse.Lib.Task.Running))
  :named disc_equation_Pulse.Lib.Task.Running))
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
; Equation for Pulse.Lib.Core.emp_inames
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
     (Pulse.Lib.Core.emp_inames @u0)
     (FStar.GhostSet.empty U_zero Pulse.Lib.Core.iname))
    :pattern
     (;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
      (Pulse.Lib.Core.emp_inames @u0))
    :qid equation_Pulse.Lib.Core.emp_inames))
  :named equation_Pulse.Lib.Core.emp_inames))
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for Pulse.Lib.Send.is_send
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(169,4-169,11); use=Pulse.Lib.Send.fsti(169,4-169,11)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Send.is_send @x0)
     (Pulse.Lib.Send.is_send_across Pulse.Lib.Loc.loc_id Pulse.Lib.Loc.process_of@tok @x0))
    :pattern ((Pulse.Lib.Send.is_send @x0))
    :qid equation_Pulse.Lib.Send.is_send))
  :named equation_Pulse.Lib.Send.is_send))
; Equation for Pulse.Lib.Send.is_send_across
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,5-29,19); use=Pulse.Lib.Send.fsti(29,5-29,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Send.is_send_across @x0 @x1 @x2)
     (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2))
    :pattern ((Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Send.is_send_across))
  :named equation_Pulse.Lib.Send.is_send_across))
; Equation for Pulse.Lib.Task.handle_done
;;; Fact-ids: Name Pulse.Lib.Task.handle_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(715,4-715,15); use=Pulse.Lib.Task.fst(715,4-715,15)
  (forall ((@x0 Term))
   (! (=
     (Valid (Pulse.Lib.Task.handle_done @x0))
     ;; def=Pulse.Lib.Task.fst(716,2-718,28); use=Pulse.Lib.Task.fst(716,2-718,28)
     (Valid
      ;; def=Pulse.Lib.Task.fst(716,2-718,28); use=Pulse.Lib.Task.fst(716,2-718,28)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       Pulse.Lib.Task.task_state
       (Tm_abs_4e7ea32ef36afcf1062850844bfc139d @x0))))
    :pattern ((Pulse.Lib.Task.handle_done @x0))
    :qid equation_Pulse.Lib.Task.handle_done))
  :named equation_Pulse.Lib.Task.handle_done))
; Equation for Pulse.Lib.Task.is_send_tag
;;; Fact-ids: Name Pulse.Lib.Task.is_send_tag; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(98,4-98,15); use=Pulse.Lib.Task.fst(98,4-98,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Task.is_send_tag @x0 @x1) (Pulse.Lib.Core.emp Dummy_value))
    :pattern ((Pulse.Lib.Task.is_send_tag @x0 @x1))
    :qid equation_Pulse.Lib.Task.is_send_tag))
  :named equation_Pulse.Lib.Task.is_send_tag))
; Equation for Pulse.Lib.Task.ite
;;; Fact-ids: Name Pulse.Lib.Task.ite; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(1266,4-1266,7); use=Pulse.Lib.Task.fst(1266,4-1266,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Task.ite @x0 @x1 @x2) (let ((@lb3 @x0)) (ite (= @lb3 (BoxBool true)) @x1 @x2)))
    :pattern ((Pulse.Lib.Task.ite @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Task.ite))
  :named equation_Pulse.Lib.Task.ite))
; Equation for Pulse.Lib.Task.state_pred
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(114,4-114,14); use=Pulse.Lib.Task.fst(114,4-114,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Pulse.Lib.Task.state_pred @x0 @x1 @x2))
     ;; def=Pulse.Lib.Task.fst(119,2-126,50); use=Pulse.Lib.Task.fst(119,2-126,50)
     (Valid
      ;; def=Pulse.Lib.Task.fst(119,2-126,50); use=Pulse.Lib.Task.fst(119,2-126,50)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       Pulse.Lib.Task.task_state
       (Tm_abs_1170e689117e8f3a73e0acaa8cffff73 @x2 @x0 @x1))))
    :pattern ((Pulse.Lib.Task.state_pred @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Task.state_pred))
  :named equation_Pulse.Lib.Task.state_pred))
; Equation for Pulse.Lib.Task.state_res
;;; Fact-ids: Name Pulse.Lib.Task.state_res; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(72,4-72,13); use=Pulse.Lib.Task.fst(72,4-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3)
     (let ((@lb4 @x3))
      (ite
       (is-Pulse.Lib.Task.Ready @lb4)
       @x0
       (ite
        (is-Pulse.Lib.Task.Running @lb4)
        (Pulse.Lib.Core.emp Dummy_value)
        (ite
         (is-Pulse.Lib.Task.Done @lb4)
         @x1
         (ite
          (is-Pulse.Lib.Task.Claimed @lb4)
          (Pulse.Lib.AnchoredReference.anchored
           Pulse.Lib.Task.task_state
           (Pulse.Lib.Task.p_st Dummy_value)
           (Pulse.Lib.Task.anchor_rel Dummy_value)
           @x2
           Pulse.Lib.Task.Claimed@tok)
          Tm_unit))))))
    :pattern ((Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Task.state_res))
  :named equation_Pulse.Lib.Task.state_res))
; Equation for Pulse.Lib.Task.task_done
;;; Fact-ids: Name Pulse.Lib.Task.task_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(720,4-720,13); use=Pulse.Lib.Task.fst(720,4-720,13)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.task_done @x0)
     (Pulse.Lib.Task.handle_done (Pulse.Lib.Task.__proj__Mktask_t__item__h @x0)))
    :pattern ((Pulse.Lib.Task.task_done @x0))
    :qid equation_Pulse.Lib.Task.task_done))
  :named equation_Pulse.Lib.Task.task_done))
; Equation for Pulse.Lib.Task.task_f
;;; Fact-ids: Name Pulse.Lib.Task.task_f; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fsti(26,4-26,10); use=Pulse.Lib.Task.fsti(26,4-26,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Task.task_f @x0 @x1)
     (Pulse.Lib.Core.stt_div U_zero Prims.unit @x0 (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1)))
    :pattern ((Pulse.Lib.Task.task_f @x0 @x1))
    :qid equation_Pulse.Lib.Task.task_f))
  :named equation_Pulse.Lib.Task.task_f))
; Equation for Pulse.Lib.Task.task_thunk_typing
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(137,4-137,21); use=Pulse.Lib.Task.fst(137,4-137,21)
  (forall ((@x0 Term))
   (! (=
     (Valid (Pulse.Lib.Task.task_thunk_typing @x0))
     ;; def=Pulse.Lib.Task.fst(138,2-138,63); use=Pulse.Lib.Task.fst(138,2-138,63)
     (Valid
      ;; def=Pulse.Lib.Task.fst(138,2-138,63); use=Pulse.Lib.Task.fst(138,2-138,63)
      (Pulse.Lib.Core.op_exists_Star
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       Pulse.Lib.Core.slprop
       (Tm_abs_e93690ced62c2eda471edfd39a4cc46f @x0))))
    :pattern ((Pulse.Lib.Task.task_thunk_typing @x0))
    :qid equation_Pulse.Lib.Task.task_thunk_typing))
  :named equation_Pulse.Lib.Task.task_thunk_typing))
; Equation for Pulse.Lib.Task.task_thunk_typing_core
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing_core; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(131,4-131,26); use=Pulse.Lib.Task.fst(131,4-131,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Task.task_thunk_typing_core @x0 @x1 @x2 @x3)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.slprop_ref_pts_to (Pulse.Lib.Task.__proj__Mktask_t__item__pre @x0) @x1)
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.Core.slprop_ref_pts_to (Pulse.Lib.Task.__proj__Mktask_t__item__post @x0) @x2)
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Task.is_send_tag @x2 @x3)
        (Pulse.Lib.Core.pure
         (FStar.Dyn.dyn_has_ty
          U_zero
          (Pulse.Lib.Task.__proj__Mktask_t__item__thunk @x0)
          (Pulse.Lib.Task.task_type @x1 @x2)))))))
    :pattern ((Pulse.Lib.Task.task_thunk_typing_core @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Task.task_thunk_typing_core))
  :named equation_Pulse.Lib.Task.task_thunk_typing_core))
; Equation for Pulse.Lib.Task.task_type
;;; Fact-ids: Name Pulse.Lib.Task.task_type; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(128,4-128,13); use=Pulse.Lib.Task.fst(128,4-128,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Task.task_type @x0 @x1) (Tm_arrow_467df73d4d06f2bbbc149f06ba04c766 @x0 @x1))
    :pattern ((Pulse.Lib.Task.task_type @x0 @x1))
    :qid equation_Pulse.Lib.Task.task_type))
  :named equation_Pulse.Lib.Task.task_type))
; Equation for Pulse.Lib.Task.unclaimed
;;; Fact-ids: Name Pulse.Lib.Task.unclaimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(44,4-44,13); use=Pulse.Lib.Task.fst(44,4-44,13)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.unclaimed @x0)
     (let ((@lb1 @x0)) (ite (is-Pulse.Lib.Task.Claimed @lb1) Pulse.Lib.Task.Done@tok @lb1)))
    :pattern ((Pulse.Lib.Task.unclaimed @x0))
    :qid equation_Pulse.Lib.Task.unclaimed))
  :named equation_Pulse.Lib.Task.unclaimed))
; Equation for Pulse.Lib.Task.up
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(100,4-100,6); use=Pulse.Lib.Task.fst(100,4-100,6)
  (forall ((@x0 Term))
   (! (=
     (Valid (Pulse.Lib.Task.up @x0))
     ;; def=Pulse.Lib.Task.fst(101,2-101,66); use=Pulse.Lib.Task.fst(101,2-101,66)
     (Valid
      ;; def=Pulse.Lib.Task.fst(101,2-101,66); use=Pulse.Lib.Task.fst(101,2-101,66)
      (Pulse.Lib.Core.op_exists_Star
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       Pulse.Lib.Core.slprop
       (Tm_abs_7a38add9774353156d641569a1776524 @x0))))
    :pattern ((Pulse.Lib.Task.up @x0))
    :qid equation_Pulse.Lib.Task.up))
  :named equation_Pulse.Lib.Task.up))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Task.all_state_pred
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(159,8-159,22); use=Pulse.Lib.Task.fst(159,8-159,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
     (=
      (Pulse.Lib.Task.all_state_pred.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (is-Prims.Nil @lb2)
        (Pulse.Lib.Core.emp Dummy_value)
        (ite
         (is-Prims.Cons @lb2)
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.Task.task_thunk_typing (Prims.Cons_@hd @lb2))
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.Task.state_pred
            (Pulse.Lib.Task.__proj__Mktask_t__item__pre (Prims.Cons_@hd @lb2))
            (Pulse.Lib.Task.__proj__Mktask_t__item__post (Prims.Cons_@hd @lb2))
            (Pulse.Lib.Task.__proj__Mktask_t__item__h (Prims.Cons_@hd @lb2)))
           (Pulse.Lib.Task.all_state_pred.fuel_instrumented @u0 (Prims.Cons_@tl @lb2))))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Task.all_state_pred.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Task.all_tasks_done
;;; Fact-ids: Name Pulse.Lib.Task.all_tasks_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(724,8-724,22); use=Pulse.Lib.Task.fst(724,8-724,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
     (=
      (Pulse.Lib.Task.all_tasks_done.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (is-Prims.Nil @lb2)
        (Pulse.Lib.Core.emp Dummy_value)
        (ite
         (is-Prims.Cons @lb2)
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.Task.task_done (Prims.Cons_@hd @lb2))
          (Pulse.Lib.Task.all_tasks_done.fuel_instrumented @u0 (Prims.Cons_@tl @lb2)))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Task.all_tasks_done.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
; fresh token
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 102 (Term_constr_id (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1)))
    :pattern ((Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
    :qid fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
  :named fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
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
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.iname))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.inames))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Loc.process_of@tok Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
     ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Loc.process_of@tok @x1) (Pulse.Lib.Loc.process_of @x1))
       :pattern ((Pulse.Lib.Loc.process_of @x1))
       :qid function_token_typing_Pulse.Lib.Loc.process_of.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Loc.process_of@tok))
    :qid function_token_typing_Pulse.Lib.Loc.process_of))
  :named function_token_typing_Pulse.Lib.Loc.process_of))
; haseq for Tm_refine_871d4c483a400b90d0aaa19c61422280
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_871d4c483a400b90d0aaa19c61422280))
   (Valid (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)))
  :named haseqTm_refine_871d4c483a400b90d0aaa19c61422280))
; haseq for Tm_refine_f8054487d11620960cfe08a12ee2a7a5
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1))))
    :qid haseqTm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named haseqTm_refine_f8054487d11620960cfe08a12ee2a7a5))
; interpretation_Tm_abs_1170e689117e8f3a73e0acaa8cffff73
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(120,4-126,50); use=Pulse.Lib.Task.fst(120,4-126,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_1170e689117e8f3a73e0acaa8cffff73 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
            (Pulse.Lib.Box.box Pulse.Lib.Task.task_state))
           Pulse.Lib.Task.task_state)
          (Pulse.Lib.Box.has_pts_to_box Pulse.Lib.Task.task_state))
         (Pulse.Lib.Task.__proj__Mkhandle__item__state @x1))
        (let ((@lb4 (Pulse.Lib.Task.uu___is_Running @x0)))
         (ite (= @lb4 (BoxBool true)) (BoxReal 0.5) (BoxReal 1.0))))
       (Pulse.Lib.Task.unclaimed @x0))
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.AnchoredReference.pts_to
        Pulse.Lib.Task.task_state
        (Pulse.Lib.Task.p_st Dummy_value)
        (Pulse.Lib.Task.anchor_rel Dummy_value)
        (Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x1)
        (BoxReal 1.0)
        @x0)
       (Pulse.Lib.Task.state_res
        (Pulse.Lib.Task.up @x2)
        (Pulse.Lib.Task.up @x3)
        (Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x1)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_1170e689117e8f3a73e0acaa8cffff73 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_1170e689117e8f3a73e0acaa8cffff73))
  :named interpretation_Tm_abs_1170e689117e8f3a73e0acaa8cffff73))
; interpretation_Tm_abs_2177cc34e2d279afd14149989113927b
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(138,25-138,63); use=Pulse.Lib.Task.fst(138,25-138,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2177cc34e2d279afd14149989113927b @x1 @x2 @x3) @x0)
     (Pulse.Lib.Task.task_thunk_typing_core @x2 @x3 @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_2177cc34e2d279afd14149989113927b @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2177cc34e2d279afd14149989113927b))
  :named interpretation_Tm_abs_2177cc34e2d279afd14149989113927b))
; interpretation_Tm_abs_4e7ea32ef36afcf1062850844bfc139d
;;; Fact-ids: Name Pulse.Lib.Task.handle_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(717,4-718,28); use=Pulse.Lib.Task.fst(717,4-718,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_4e7ea32ef36afcf1062850844bfc139d @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.pure
       (Prims.l_or
        (Prims.eq2 U_zero Pulse.Lib.Task.task_state @x0 Pulse.Lib.Task.Done@tok)
        (Prims.eq2 U_zero Pulse.Lib.Task.task_state @x0 Pulse.Lib.Task.Claimed@tok)))
      (Pulse.Lib.AnchoredReference.snapshot
       Pulse.Lib.Task.task_state
       (Pulse.Lib.Task.p_st Dummy_value)
       (Pulse.Lib.Task.anchor_rel Dummy_value)
       (Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x1)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_4e7ea32ef36afcf1062850844bfc139d @x1) @x0))
    :qid interpretation_Tm_abs_4e7ea32ef36afcf1062850844bfc139d))
  :named interpretation_Tm_abs_4e7ea32ef36afcf1062850844bfc139d))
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
; interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0) (Pulse.Lib.Core.on @x1 @x2))
    :pattern ((ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
; interpretation_Tm_abs_7a38add9774353156d641569a1776524
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(101,12-101,66); use=Pulse.Lib.Task.fst(101,12-101,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_7a38add9774353156d641569a1776524 @x1) @x0)
     (Pulse.Lib.Core.op_exists_Star
      (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
      (Pulse.Lib.Send.is_send @x0)
      (Tm_abs_ec12bc18417078a2645a71ccf379856b @x0 @x1)))
    :pattern ((ApplyTT (Tm_abs_7a38add9774353156d641569a1776524 @x1) @x0))
    :qid interpretation_Tm_abs_7a38add9774353156d641569a1776524))
  :named interpretation_Tm_abs_7a38add9774353156d641569a1776524))
; interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(563,19-563,23); use=Pulse.Lib.Core.fsti(564,46-564,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1) @x0) @x1)
    :pattern ((ApplyTT (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1) @x0))
    :qid interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
  :named interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
; interpretation_Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(138,19-138,63); use=Pulse.Lib.Task.fst(138,19-138,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb @x1 @x2) @x0)
     (Pulse.Lib.Core.op_exists_Star
      (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
      (Pulse.Lib.Send.is_send @x0)
      (Tm_abs_2177cc34e2d279afd14149989113927b @x0 @x1 @x2)))
    :pattern ((ApplyTT (Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb))
  :named interpretation_Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb))
; interpretation_Tm_abs_e93690ced62c2eda471edfd39a4cc46f
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(138,14-138,63); use=Pulse.Lib.Task.fst(138,14-138,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_e93690ced62c2eda471edfd39a4cc46f @x1) @x0)
     (Pulse.Lib.Core.op_exists_Star
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      Pulse.Lib.Core.slprop
      (Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_e93690ced62c2eda471edfd39a4cc46f @x1) @x0))
    :qid interpretation_Tm_abs_e93690ced62c2eda471edfd39a4cc46f))
  :named interpretation_Tm_abs_e93690ced62c2eda471edfd39a4cc46f))
; interpretation_Tm_abs_ec12bc18417078a2645a71ccf379856b
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(101,18-101,66); use=Pulse.Lib.Task.fst(101,18-101,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_ec12bc18417078a2645a71ccf379856b @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.slprop_ref_pts_to @x2 @x1)
      (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Task.is_send_tag @x1 @x0) @x1)))
    :pattern ((ApplyTT (Tm_abs_ec12bc18417078a2645a71ccf379856b @x1 @x2) @x0))
    :qid interpretation_Tm_abs_ec12bc18417078a2645a71ccf379856b))
  :named interpretation_Tm_abs_ec12bc18417078a2645a71ccf379856b))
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
; kinding_Tm_arrow_03b71765abaab0e631c2f4b23a3124f5
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! (HasType
   Tm_arrow_03b71765abaab0e631c2f4b23a3124f5
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03b71765abaab0e631c2f4b23a3124f5))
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
; kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
; kinding_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
;;; Fact-ids: Name Pulse.Lib.Primitives.cas; Namespace Pulse.Lib.Primitives
(assert
 (! (HasType
   Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b))
; kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 (Tm_type U_zero))
  :named kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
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
; kinding_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766
;;; Fact-ids: Name Pulse.Lib.Task.task_type; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(129,2-129,25); use=Pulse.Lib.Task.fst(129,2-129,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_467df73d4d06f2bbbc149f06ba04c766 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_467df73d4d06f2bbbc149f06ba04c766 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766))
  :named kinding_Tm_arrow_467df73d4d06f2bbbc149f06ba04c766))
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
; kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
  :named kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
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
; kinding_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(98,25-98,34); use=Pulse.Lib.Task.fst(101,2-101,9)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a))
  :named kinding_Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a))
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
; kinding_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c
;;; Fact-ids: Name Pulse.Lib.Core.later; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c))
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
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Lemma: FStar.GhostSet.mem_empty
;;; Fact-ids: Name FStar.GhostSet.mem_empty; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (not (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_FStar.GhostSet.mem_empty))
  :named lemma_FStar.GhostSet.mem_empty))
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
; Lemma: Pulse.Lib.Core.timeless_on
;;; Fact-ids: Name Pulse.Lib.Core.timeless_on; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_on))
  :named lemma_Pulse.Lib.Core.timeless_on))
; Lemma: Pulse.Lib.Core.timeless_pure
;;; Fact-ids: Name Pulse.Lib.Core.timeless_pure; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_pure))
  :named lemma_Pulse.Lib.Core.timeless_pure))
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
; Lemma: Pulse.Lib.Loc.process_of_idem
;;; Fact-ids: Name Pulse.Lib.Loc.process_of_idem; Namespace Pulse.Lib.Loc
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     ;; def=Pulse.Lib.Loc.fsti(23,39-23,82); use=Pulse.Lib.Loc.fsti(23,39-23,82)
     (= (Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of @x0)) (Pulse.Lib.Loc.process_of @x0)))
    :pattern ((Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of @x0)))
    :qid lemma_Pulse.Lib.Loc.process_of_idem))
  :named lemma_Pulse.Lib.Loc.process_of_idem))
; Lemma: Pulse.Lib.Pervasives.inames_ext
;;; Fact-ids: Name Pulse.Lib.Pervasives.inames_ext; Namespace Pulse.Lib.Pervasives
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Pervasives.fst(55,20-55,64); use=Pulse.Lib.Pervasives.fst(55,20-55,64)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.iname)
         ;; def=Pulse.Lib.Pervasives.fst(55,30-55,64); use=Pulse.Lib.Pervasives.fst(55,30-55,64)
         (iff
          ;; def=Pulse.Lib.Pervasives.fst(55,30-55,44); use=Pulse.Lib.Pervasives.fst(55,30-55,44)
          (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x0))
          ;; def=Pulse.Lib.Pervasives.fst(55,50-55,64); use=Pulse.Lib.Pervasives.fst(55,50-55,64)
          (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x1))))
        :qid lemma_Pulse.Lib.Pervasives.inames_ext.1)))
     ;; def=Pulse.Lib.Pervasives.fst(56,19-56,29); use=Pulse.Lib.Pervasives.fst(56,19-56,29)
     (= @x0 @x1))
    :pattern ((Prims.eq2 U_zero Pulse.Lib.Core.inames @x0 @x1))
    :qid lemma_Pulse.Lib.Pervasives.inames_ext))
  :named lemma_Pulse.Lib.Pervasives.inames_ext))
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
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkhandle__item__g_state; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(95,2-95,9); use=Pulse.Lib.Task.fst(95,2-95,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x0) (Pulse.Lib.Task.Mkhandle_@g_state @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x0))
    :qid proj_equation_Pulse.Lib.Task.Mkhandle_@g_state))
  :named proj_equation_Pulse.Lib.Task.Mkhandle_@g_state))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkhandle__item__state; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(94,2-94,7); use=Pulse.Lib.Task.fst(94,2-94,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mkhandle__item__state @x0) (Pulse.Lib.Task.Mkhandle_@state @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mkhandle__item__state @x0))
    :qid proj_equation_Pulse.Lib.Task.Mkhandle_@state))
  :named proj_equation_Pulse.Lib.Task.Mkhandle_@state))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__h; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(108,2-108,3); use=Pulse.Lib.Task.fst(108,2-108,3)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mktask_t__item__h @x0) (Pulse.Lib.Task.Mktask_t_@h @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__h @x0))
    :qid proj_equation_Pulse.Lib.Task.Mktask_t_@h))
  :named proj_equation_Pulse.Lib.Task.Mktask_t_@h))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__post; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(106,2-106,6); use=Pulse.Lib.Task.fst(106,2-106,6)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mktask_t__item__post @x0) (Pulse.Lib.Task.Mktask_t_@post @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__post @x0))
    :qid proj_equation_Pulse.Lib.Task.Mktask_t_@post))
  :named proj_equation_Pulse.Lib.Task.Mktask_t_@post))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__pre; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(105,2-105,5); use=Pulse.Lib.Task.fst(105,2-105,5)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mktask_t__item__pre @x0) (Pulse.Lib.Task.Mktask_t_@pre @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__pre @x0))
    :qid proj_equation_Pulse.Lib.Task.Mktask_t_@pre))
  :named proj_equation_Pulse.Lib.Task.Mktask_t_@pre))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__thunk; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(111,2-111,7); use=Pulse.Lib.Task.fst(111,2-111,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mktask_t__item__thunk @x0) (Pulse.Lib.Task.Mktask_t_@thunk @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__thunk @x0))
    :qid proj_equation_Pulse.Lib.Task.Mktask_t_@thunk))
  :named proj_equation_Pulse.Lib.Task.Mktask_t_@thunk))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(75,22-75,45); use=Pulse.Lib.Core.fsti(75,22-75,45)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fsti(75,33-75,43)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fsti(75,33-75,43)
       (Pulse.Lib.Core.timeless @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :qid refinement_interpretation_Tm_refine_871d4c483a400b90d0aaa19c61422280))
  :named refinement_interpretation_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
      (= (ApplyTT @x2 @x3) (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_interpretation_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Loc.process_of@tok @x0) (Pulse.Lib.Loc.process_of @x0))
    :pattern ((ApplyTT Pulse.Lib.Loc.process_of@tok @x0))
    :qid token_correspondence_Pulse.Lib.Loc.process_of))
  :named token_correspondence_Pulse.Lib.Loc.process_of))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(159,8-159,22); use=Pulse.Lib.Task.fst(159,8-159,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
     (HasType (Pulse.Lib.Task.all_state_pred.fuel_instrumented @u0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.all_state_pred.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Task.all_state_pred.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Task.all_tasks_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(724,8-724,22); use=Pulse.Lib.Task.fst(724,8-724,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
     (HasType (Pulse.Lib.Task.all_tasks_done.fuel_instrumented @u0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.all_tasks_done.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Task.all_tasks_done.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fsti(24,4-24,14); use=FStar.Dyn.fsti(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 FStar.Dyn.dyn) (HasType @x2 (Tm_type @u0)))
     (HasType (FStar.Dyn.dyn_has_ty @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Dyn.dyn_has_ty @u0 @x1 @x2))
    :qid typing_FStar.Dyn.dyn_has_ty))
  :named typing_FStar.Dyn.dyn_has_ty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(27,4-27,7); use=FStar.GhostSet.fsti(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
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
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.anchored; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(53,4-53,12); use=Pulse.Lib.AnchoredReference.fsti(53,4-53,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1))
      (HasType @x3 (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
      (HasType @x4 @x0))
     (HasType
      (Pulse.Lib.AnchoredReference.anchored @x0 @x1 @x2 @x3 @x4)
      Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :pattern ((Pulse.Lib.AnchoredReference.anchored @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.AnchoredReference.anchored))
  :named typing_Pulse.Lib.AnchoredReference.anchored))
; free var typing
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.pts_to; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(43,4-43,10); use=Pulse.Lib.AnchoredReference.fsti(43,4-43,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1))
      (HasType @x3 (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
      (HasType @x4 PulseCore.FractionalPermission.perm)
      (HasType @x5 @x0))
     (HasType
      (Pulse.Lib.AnchoredReference.pts_to @x0 @x1 @x2 @x3 @x4 @x5)
      Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :pattern ((Pulse.Lib.AnchoredReference.pts_to @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.AnchoredReference.pts_to))
  :named typing_Pulse.Lib.AnchoredReference.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.snapshot; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(64,4-64,12); use=Pulse.Lib.AnchoredReference.fsti(64,4-64,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1))
      (HasType @x3 (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
      (HasType @x4 @x0))
     (HasType
      (Pulse.Lib.AnchoredReference.snapshot @x0 @x1 @x2 @x3 @x4)
      Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :pattern ((Pulse.Lib.AnchoredReference.snapshot @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.AnchoredReference.snapshot))
  :named typing_Pulse.Lib.AnchoredReference.snapshot))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp_inames @u0) Pulse.Lib.Core.inames)
    :pattern ((Pulse.Lib.Core.emp_inames @u0))
    :qid typing_Pulse.Lib.Core.emp_inames))
  :named typing_Pulse.Lib.Core.emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(530,4-530,6); use=Pulse.Lib.Core.fsti(530,4-530,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.on @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.on @x0 @x1))
    :qid typing_Pulse.Lib.Core.on))
  :named typing_Pulse.Lib.Core.on))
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
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(81,4-81,8); use=Pulse.Lib.Core.fsti(81,4-81,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Pulse.Lib.Core.pure @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid typing_Pulse.Lib.Core.pure))
  :named typing_Pulse.Lib.Core.pure))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop_ref_pts_to; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(632,4-632,21); use=Pulse.Lib.Core.fsti(632,4-632,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop_ref) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.slprop_ref_pts_to @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.slprop_ref_pts_to @x0 @x1))
    :qid typing_Pulse.Lib.Core.slprop_ref_pts_to))
  :named typing_Pulse.Lib.Core.slprop_ref_pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(220,4-220,7); use=Pulse.Lib.Core.fsti(220,4-220,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Pulse.Lib.Core.slprop)
      (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.stt @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Core.stt @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.stt))
  :named typing_Pulse.Lib.Core.stt))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(271,4-271,11); use=Pulse.Lib.Core.fsti(271,4-271,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Pulse.Lib.Core.slprop)
      (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.stt_div @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Core.stt_div @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.stt_div))
  :named typing_Pulse.Lib.Core.stt_div))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt_ghost; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(456,4-456,13); use=Pulse.Lib.Core.fsti(456,4-456,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Pulse.Lib.Core.inames)
      (HasType @x3 Pulse.Lib.Core.slprop)
      (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType
      (Pulse.Lib.Core.stt_ghost @u0 @x1 @x2 @x3 @x4)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((Pulse.Lib.Core.stt_ghost @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Core.stt_ghost))
  :named typing_Pulse.Lib.Core.stt_ghost))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (Pulse.Lib.Loc.process_of @x0) Pulse.Lib.Loc.loc_id))
    :pattern ((Pulse.Lib.Loc.process_of @x0))
    :qid typing_Pulse.Lib.Loc.process_of))
  :named typing_Pulse.Lib.Loc.process_of))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(169,4-169,11); use=Pulse.Lib.Send.fsti(169,4-169,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType
      (Pulse.Lib.Send.is_send @x0)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.is_send @x0))
    :qid typing_Pulse.Lib.Send.is_send))
  :named typing_Pulse.Lib.Send.is_send))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,5-29,19); use=Pulse.Lib.Send.fsti(29,5-29,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Send.is_send_across @x0 @x1 @x2)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Send.is_send_across))
  :named typing_Pulse.Lib.Send.is_send_across))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkhandle__item__g_state; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(95,2-95,9); use=Pulse.Lib.Task.fst(95,2-95,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.handle)
     (HasType
      (Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x0)
      (Pulse.Lib.AnchoredReference.ref
       Pulse.Lib.Task.task_state
       (Pulse.Lib.Task.p_st Dummy_value)
       (Pulse.Lib.Task.anchor_rel Dummy_value))))
    :pattern ((Pulse.Lib.Task.__proj__Mkhandle__item__g_state @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mkhandle__item__g_state))
  :named typing_Pulse.Lib.Task.__proj__Mkhandle__item__g_state))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkhandle__item__state; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(94,2-94,7); use=Pulse.Lib.Task.fst(94,2-94,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.handle)
     (HasType
      (Pulse.Lib.Task.__proj__Mkhandle__item__state @x0)
      (Pulse.Lib.Box.box Pulse.Lib.Task.task_state)))
    :pattern ((Pulse.Lib.Task.__proj__Mkhandle__item__state @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mkhandle__item__state))
  :named typing_Pulse.Lib.Task.__proj__Mkhandle__item__state))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__h; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(108,2-108,3); use=Pulse.Lib.Task.fst(108,2-108,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_t)
     (HasType (Pulse.Lib.Task.__proj__Mktask_t__item__h @x0) Pulse.Lib.Task.handle))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__h @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mktask_t__item__h))
  :named typing_Pulse.Lib.Task.__proj__Mktask_t__item__h))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__post; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(106,2-106,6); use=Pulse.Lib.Task.fst(106,2-106,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_t)
     (HasType (Pulse.Lib.Task.__proj__Mktask_t__item__post @x0) Pulse.Lib.Core.slprop_ref))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__post @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mktask_t__item__post))
  :named typing_Pulse.Lib.Task.__proj__Mktask_t__item__post))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__pre; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(105,2-105,5); use=Pulse.Lib.Task.fst(105,2-105,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_t)
     (HasType (Pulse.Lib.Task.__proj__Mktask_t__item__pre @x0) Pulse.Lib.Core.slprop_ref))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__pre @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mktask_t__item__pre))
  :named typing_Pulse.Lib.Task.__proj__Mktask_t__item__pre))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mktask_t__item__thunk; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(111,2-111,7); use=Pulse.Lib.Task.fst(111,2-111,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_t)
     (HasType (Pulse.Lib.Task.__proj__Mktask_t__item__thunk @x0) FStar.Dyn.dyn))
    :pattern ((Pulse.Lib.Task.__proj__Mktask_t__item__thunk @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mktask_t__item__thunk))
  :named typing_Pulse.Lib.Task.__proj__Mktask_t__item__thunk))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(159,8-159,22); use=Pulse.Lib.Task.fst(159,8-159,22)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
     (HasType (Pulse.Lib.Task.all_state_pred @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.all_state_pred @x0))
    :qid typing_Pulse.Lib.Task.all_state_pred))
  :named typing_Pulse.Lib.Task.all_state_pred))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.all_tasks_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(724,8-724,22); use=Pulse.Lib.Task.fst(724,8-724,22)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
     (HasType (Pulse.Lib.Task.all_tasks_done @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.all_tasks_done @x0))
    :qid typing_Pulse.Lib.Task.all_tasks_done))
  :named typing_Pulse.Lib.Task.all_tasks_done))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.handle_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(715,4-715,15); use=Pulse.Lib.Task.fst(715,4-715,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.handle)
     (HasType (Pulse.Lib.Task.handle_done @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.handle_done @x0))
    :qid typing_Pulse.Lib.Task.handle_done))
  :named typing_Pulse.Lib.Task.handle_done))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.is_send_tag; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(98,4-98,15); use=Pulse.Lib.Task.fst(98,4-98,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 (Pulse.Lib.Send.is_send @x0)))
     (HasType (Pulse.Lib.Task.is_send_tag @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.is_send_tag @x0 @x1))
    :qid typing_Pulse.Lib.Task.is_send_tag))
  :named typing_Pulse.Lib.Task.is_send_tag))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.ite; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(1266,4-1266,7); use=Pulse.Lib.Task.fst(1266,4-1266,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.bool)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Task.ite @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.ite @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Task.ite))
  :named typing_Pulse.Lib.Task.ite))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(114,4-114,14); use=Pulse.Lib.Task.fst(114,4-114,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop_ref)
      (HasType @x1 Pulse.Lib.Core.slprop_ref)
      (HasType @x2 Pulse.Lib.Task.handle))
     (HasType (Pulse.Lib.Task.state_pred @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.state_pred @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Task.state_pred))
  :named typing_Pulse.Lib.Task.state_pred))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.state_res; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(72,4-72,13); use=Pulse.Lib.Task.fst(72,4-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType
       @x2
       (Pulse.Lib.AnchoredReference.ref
        Pulse.Lib.Task.task_state
        (Pulse.Lib.Task.p_st Dummy_value)
        (Pulse.Lib.Task.anchor_rel Dummy_value)))
      (HasType @x3 Pulse.Lib.Task.task_state))
     (HasType (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Task.state_res))
  :named typing_Pulse.Lib.Task.state_res))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.task_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(720,4-720,13); use=Pulse.Lib.Task.fst(720,4-720,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_t)
     (HasType (Pulse.Lib.Task.task_done @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.task_done @x0))
    :qid typing_Pulse.Lib.Task.task_done))
  :named typing_Pulse.Lib.Task.task_done))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.task_f; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fsti(26,4-26,10); use=Pulse.Lib.Task.fsti(26,4-26,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Task.task_f @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Task.task_f @x0 @x1))
    :qid typing_Pulse.Lib.Task.task_f))
  :named typing_Pulse.Lib.Task.task_f))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(137,4-137,21); use=Pulse.Lib.Task.fst(137,4-137,21)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_t)
     (HasType (Pulse.Lib.Task.task_thunk_typing @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.task_thunk_typing @x0))
    :qid typing_Pulse.Lib.Task.task_thunk_typing))
  :named typing_Pulse.Lib.Task.task_thunk_typing))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing_core; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(131,4-131,26); use=Pulse.Lib.Task.fst(131,4-131,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Task.task_t)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop)
      (HasType @x3 (Pulse.Lib.Send.is_send @x2)))
     (HasType (Pulse.Lib.Task.task_thunk_typing_core @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.task_thunk_typing_core @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Task.task_thunk_typing_core))
  :named typing_Pulse.Lib.Task.task_thunk_typing_core))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.task_type; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(128,4-128,13); use=Pulse.Lib.Task.fst(128,4-128,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Task.task_type @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Task.task_type @x0 @x1))
    :qid typing_Pulse.Lib.Task.task_type))
  :named typing_Pulse.Lib.Task.task_type))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.unclaimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(44,4-44,13); use=Pulse.Lib.Task.fst(44,4-44,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.unclaimed @x0) Pulse.Lib.Task.task_state))
    :pattern ((Pulse.Lib.Task.unclaimed @x0))
    :qid typing_Pulse.Lib.Task.unclaimed))
  :named typing_Pulse.Lib.Task.unclaimed))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(100,4-100,6); use=Pulse.Lib.Task.fst(100,4-100,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop_ref)
     (HasType (Pulse.Lib.Task.up @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.up @x0))
    :qid typing_Pulse.Lib.Task.up))
  :named typing_Pulse.Lib.Task.up))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Running; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(40,4-40,11); use=Pulse.Lib.Task.fst(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Running @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Running @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Running))
  :named typing_Pulse.Lib.Task.uu___is_Running))
; typing_Tm_abs_1170e689117e8f3a73e0acaa8cffff73
;;; Fact-ids: Name Pulse.Lib.Task.state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(120,4-126,50); use=Pulse.Lib.Task.fst(120,4-126,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_1170e689117e8f3a73e0acaa8cffff73 @x0 @x1 @x2)
     Tm_arrow_03b71765abaab0e631c2f4b23a3124f5)
    :pattern ((Tm_abs_1170e689117e8f3a73e0acaa8cffff73 @x0 @x1 @x2))
    :qid typing_Tm_abs_1170e689117e8f3a73e0acaa8cffff73))
  :named typing_Tm_abs_1170e689117e8f3a73e0acaa8cffff73))
; typing_Tm_abs_2177cc34e2d279afd14149989113927b
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(138,25-138,63); use=Pulse.Lib.Task.fst(138,25-138,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2177cc34e2d279afd14149989113927b @x0 @x1 @x2)
     (Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a @x0))
    :pattern ((Tm_abs_2177cc34e2d279afd14149989113927b @x0 @x1 @x2))
    :qid typing_Tm_abs_2177cc34e2d279afd14149989113927b))
  :named typing_Tm_abs_2177cc34e2d279afd14149989113927b))
; typing_Tm_abs_4e7ea32ef36afcf1062850844bfc139d
;;; Fact-ids: Name Pulse.Lib.Task.handle_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(717,4-718,28); use=Pulse.Lib.Task.fst(717,4-718,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_4e7ea32ef36afcf1062850844bfc139d @x0)
     Tm_arrow_03b71765abaab0e631c2f4b23a3124f5)
    :pattern ((Tm_abs_4e7ea32ef36afcf1062850844bfc139d @x0))
    :qid typing_Tm_abs_4e7ea32ef36afcf1062850844bfc139d))
  :named typing_Tm_abs_4e7ea32ef36afcf1062850844bfc139d))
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
; typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x0 @x1))
    :qid typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
; typing_Tm_abs_7a38add9774353156d641569a1776524
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(101,12-101,66); use=Pulse.Lib.Task.fst(101,12-101,66)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_7a38add9774353156d641569a1776524 @x0)
     Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c)
    :pattern ((Tm_abs_7a38add9774353156d641569a1776524 @x0))
    :qid typing_Tm_abs_7a38add9774353156d641569a1776524))
  :named typing_Tm_abs_7a38add9774353156d641569a1776524))
; typing_Tm_abs_9529a96e97d1e8aeea35a053a245280b
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(563,19-563,23); use=Pulse.Lib.Core.fsti(564,46-564,50)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x0)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_9529a96e97d1e8aeea35a053a245280b @x0))
    :qid typing_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
  :named typing_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
; typing_Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(138,19-138,63); use=Pulse.Lib.Task.fst(138,19-138,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb @x0 @x1)
     Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c)
    :pattern ((Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb @x0 @x1))
    :qid typing_Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb))
  :named typing_Tm_abs_e7ccd0a03d625a9892eeefbf3ee40ddb))
; typing_Tm_abs_e93690ced62c2eda471edfd39a4cc46f
;;; Fact-ids: Name Pulse.Lib.Task.task_thunk_typing; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(138,14-138,63); use=Pulse.Lib.Task.fst(138,14-138,63)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_e93690ced62c2eda471edfd39a4cc46f @x0)
     Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c)
    :pattern ((Tm_abs_e93690ced62c2eda471edfd39a4cc46f @x0))
    :qid typing_Tm_abs_e93690ced62c2eda471edfd39a4cc46f))
  :named typing_Tm_abs_e93690ced62c2eda471edfd39a4cc46f))
; typing_Tm_abs_ec12bc18417078a2645a71ccf379856b
;;; Fact-ids: Name Pulse.Lib.Task.up; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(101,18-101,66); use=Pulse.Lib.Task.fst(101,18-101,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_ec12bc18417078a2645a71ccf379856b @x0 @x1)
     (Tm_arrow_c6edc1213c7480f4c6274ba8f25f739a @x0))
    :pattern ((Tm_abs_ec12bc18417078a2645a71ccf379856b @x0 @x1))
    :qid typing_Tm_abs_ec12bc18417078a2645a71ccf379856b))
  :named typing_Tm_abs_ec12bc18417078a2645a71ccf379856b))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (k: Prims.pure_post Prims.int).
;   (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(Nil? ts) /\ ~(Cons? ts) ==> Prims.l_False
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 (Prims.pure_post U_zero Prims.int))
       ;; def=Prims.fst(368,29-368,90); use=Prims.fst(397,19-397,31)
       (forall ((@x3 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Prims.fst(397,19-397,31)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Prims.fst(397,19-397,31)
          (ApplyTT @x2 @x3))
         :pattern ((ApplyTT @x2 @x3))
         :qid @query.1))
       ;; def=Pulse.Lib.Task.fst(1276,8-1276,10); use=Pulse.Lib.Task.fst(1276,8-1276,10)
       (not
        ;; def=Pulse.Lib.Task.fst(1276,8-1276,10); use=Pulse.Lib.Task.fst(1276,8-1276,10)
        (BoxBool_proj_0 (Prims.uu___is_Nil U_zero Pulse.Lib.Task.task_t @x0)))
       ;; def=Pulse.Lib.Task.fst(1276,8-1276,10); use=Pulse.Lib.Task.fst(1276,8-1276,10)
       (not
        ;; def=Pulse.Lib.Task.fst(1276,8-1276,10); use=Pulse.Lib.Task.fst(1276,8-1276,10)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero Pulse.Lib.Task.task_t @x0))))
      label_1)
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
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
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts [])).
;   Pulse.Lib.Core.emp == Pulse.Lib.Task.all_tasks_done ts
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType
        @x2
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Nil U_zero Pulse.Lib.Task.task_t)))))
      ;; def=Pulse.Lib.Task.fst(1278,14-1278,40); use=Pulse.Lib.Task.fst(1278,14-1278,40)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(1278,14-1278,40); use=Pulse.Lib.Task.fst(1278,14-1278,40)
       (= (Pulse.Lib.Core.emp Dummy_value) (Pulse.Lib.Task.all_tasks_done @x0))))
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Task.uu___is_Claimed (Term) Term)
(declare-fun Pulse.Lib.Task.uu___is_Done (Term) Term)
(declare-fun Pulse.Lib.Task.uu___is_Ready (Term) Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Claimed @x0) (BoxBool (is-Pulse.Lib.Task.Claimed @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Claimed @x0))
    :qid disc_equation_Pulse.Lib.Task.Claimed))
  :named disc_equation_Pulse.Lib.Task.Claimed))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Done @x0) (BoxBool (is-Pulse.Lib.Task.Done @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Done @x0))
    :qid disc_equation_Pulse.Lib.Task.Done))
  :named disc_equation_Pulse.Lib.Task.Done))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Ready; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(39,4-39,9); use=Pulse.Lib.Task.fst(39,4-39,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Ready @x0) (BoxBool (is-Pulse.Lib.Task.Ready @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Ready @x0))
    :qid disc_equation_Pulse.Lib.Task.Ready))
  :named disc_equation_Pulse.Lib.Task.Ready))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Claimed @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Claimed @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Claimed))
  :named typing_Pulse.Lib.Task.uu___is_Claimed))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Done @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Done @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Done))
  :named typing_Pulse.Lib.Task.uu___is_Done))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Ready; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(39,4-39,9); use=Pulse.Lib.Task.fst(39,4-39,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Ready @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Ready @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Ready))
  :named typing_Pulse.Lib.Task.uu___is_Ready))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (t: Pulse.Lib.Task.task_t) (ts': Prims.list Pulse.Lib.Task.task_t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts (t :: ts'))) (__: Prims.unit)
;   (_v_state7: FStar.Ghost.erased Pulse.Lib.Task.task_state) (st: Pulse.Lib.Task.task_state)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p st (Pulse.Lib.Task.unclaimed _v_state7)))
;   (k: Prims.pure_post Prims.int).
;   (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(Done? st) /\ ~(Running? st) /\ ~(Ready? st) /\ ~(Claimed? st) ==> Prims.l_False
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 Pulse.Lib.Task.task_t)
       (HasType @x3 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Task.task_state))
       (HasType @x7 Pulse.Lib.Task.task_state)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          (Pulse.Lib.Task.unclaimed (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6)))))
       (HasType @x9 (Prims.pure_post U_zero Prims.int))
       ;; def=Prims.fst(368,29-368,90); use=Prims.fst(397,19-397,31)
       (forall ((@x10 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Prims.fst(397,19-397,31)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Prims.fst(397,19-397,31)
          (ApplyTT @x9 @x10))
         :pattern ((ApplyTT @x9 @x10))
         :qid @query.1))
       ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
       (not
        ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
        (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Done @x7)))
       ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
       (not
        ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
        (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Running @x7)))
       ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
       (not
        ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
        (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Ready @x7)))
       ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
       (not
        ;; def=Pulse.Lib.Task.fst(1286,12-1286,14); use=Pulse.Lib.Task.fst(1286,12-1286,14)
        (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Claimed @x7))))
      label_1)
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (t: Pulse.Lib.Task.task_t) (ts': Prims.list Pulse.Lib.Task.task_t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts (t :: ts'))) (__: Prims.unit)
;   (_v_state7: FStar.Ghost.erased Pulse.Lib.Task.task_state) (st: Pulse.Lib.Task.task_state)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p st (Pulse.Lib.Task.unclaimed _v_state7)))
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p st Pulse.Lib.Task.Done)).
;   FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1288,19-1288,40): core_check_term_at_type
; @Pulse.Lib.Task.fst(1288,19-1288,40): st
; @Pulse.Lib.Task.fst(1288,19-1288,40): Tm_ST
; @Pulse.Lib.Task.fst(1287,17-1306,11): check_bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): Tm_Bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): check_tot_bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): Tm_TotBind
; check_match
; @Pulse.Lib.Task.fst(1286,6-1323,7): Tm_Match
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_tot_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_TotBind
; @Pulse.Lib.Task.fst(1284,6-1284,42): check_assert
; @Pulse.Lib.Task.fst(1284,6-1284,42): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; check_match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_Match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 Pulse.Lib.Task.task_t)
       (HasType @x3 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Task.task_state))
       (HasType @x7 Pulse.Lib.Task.task_state)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          (Pulse.Lib.Task.unclaimed (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6)))))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero Pulse.Lib.Task.task_state @x7 Pulse.Lib.Task.Done@tok))))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Valid
        ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
        (Prims.precedes
         U_zero
         U_zero
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         @x3
         @x0))))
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
(declare-fun Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
  :named refinement_kinding_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
      (or
       ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(1292,34-1292,38)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x2) Pulse.Lib.Task.Done@tok)
       ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(1292,50-1292,57)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x2) Pulse.Lib.Task.Claimed@tok))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x2)))
    :qid refinement_interpretation_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
  :named refinement_interpretation_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
; haseq for Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0))))
    :qid haseqTm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
  :named haseqTm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (t: Pulse.Lib.Task.task_t) (ts': Prims.list Pulse.Lib.Task.task_t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts (t :: ts'))) (__: Prims.unit)
;   (_v_state7: FStar.Ghost.erased Pulse.Lib.Task.task_state) (st: Pulse.Lib.Task.task_state)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p st (Pulse.Lib.Task.unclaimed _v_state7)))
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p st Pulse.Lib.Task.Done))
;   (bb: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p bb true)) (__: Prims.unit)
;   (__: Prims.squash (_v_state7 == Pulse.Lib.Task.Done \/ _v_state7 == Pulse.Lib.Task.Claimed))
;   (__: Prims.unit).
;   _v_state7 == Pulse.Lib.Task.Done \/ _v_state7 == Pulse.Lib.Task.Claimed
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1294,12-1294,47): st
; @Pulse.Lib.Task.fst(1294,12-1294,47): Tm_ST
; @Pulse.Lib.Task.fst(1294,12-1299,17): check_bind
; @Pulse.Lib.Task.fst(1294,12-1299,17): Tm_Bind
; @Pulse.Lib.Task.fst(1294,12-1299,17): check_bind
; @Pulse.Lib.Task.fst(1294,12-1299,17): Tm_Bind
; @Pulse.Lib.Task.fst(1293,12-1299,17): check_bind
; @Pulse.Lib.Task.fst(1293,12-1299,17): Tm_Bind
; @Pulse.Lib.Task.fst(1293,12-1299,17): check_bind
; @Pulse.Lib.Task.fst(1293,12-1299,17): Tm_Bind
; @Pulse.Lib.Task.fst(1292,12-1292,59): check_assert
; @Pulse.Lib.Task.fst(1292,12-1292,59): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1291,12-1291,58): check_assert
; @Pulse.Lib.Task.fst(1291,12-1291,58): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1290,12-1290,77): check_bind
; @Pulse.Lib.Task.fst(1290,12-1290,77): Tm_Bind
; @Pulse.Lib.Task.fst(1290,12-1290,77): check_assert
; @Pulse.Lib.Task.fst(1290,12-1290,77): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1290,12-1290,77): check_if
; @Pulse.Lib.Task.fst(1289,10-1306,11): Tm_If
; @Pulse.Lib.Task.fst(1287,17-1306,11): check_bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): Tm_Bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): check_tot_bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): Tm_TotBind
; check_match
; @Pulse.Lib.Task.fst(1286,6-1323,7): Tm_Match
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_tot_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_TotBind
; @Pulse.Lib.Task.fst(1284,6-1284,42): check_assert
; @Pulse.Lib.Task.fst(1284,6-1284,42): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; check_match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_Match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 Pulse.Lib.Task.task_t)
       (HasType @x3 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Task.task_state))
       (HasType @x7 Pulse.Lib.Task.task_state)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          (Pulse.Lib.Task.unclaimed (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6)))))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero Pulse.Lib.Task.task_state @x7 Pulse.Lib.Task.Done@tok)))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x6))
       (HasType @x14 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(764,23-764,44); use=Pulse.Lib.Task.fst(1294,12-1294,36)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(764,23-764,27); use=Pulse.Lib.Task.fst(1294,12-1294,36)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6) Pulse.Lib.Task.Done@tok)
       ;; def=Pulse.Lib.Task.fst(764,37-764,44); use=Pulse.Lib.Task.fst(1294,12-1294,36)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6) Pulse.Lib.Task.Claimed@tok)))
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
(declare-fun Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
  :named refinement_kinding_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
      (or
       ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(1292,34-1292,38)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x2) Pulse.Lib.Task.Done@tok)
       ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(1292,50-1292,57)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x2) Pulse.Lib.Task.Claimed@tok))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x2)))
    :qid refinement_interpretation_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
  :named refinement_interpretation_Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
; haseq for Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x0))))
    :qid haseqTm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
  :named haseqTm_refine_8c9979bbf4b58979fc3e8b0fc14d3953))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (t: Pulse.Lib.Task.task_t) (ts': Prims.list Pulse.Lib.Task.task_t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts (t :: ts'))) (__: Prims.unit)
;   (_v_state7: FStar.Ghost.erased Pulse.Lib.Task.task_state) (st: Pulse.Lib.Task.task_state)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p st (Pulse.Lib.Task.unclaimed _v_state7)))
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p st Pulse.Lib.Task.Done))
;   (bb: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p bb true)) (__: Prims.unit)
;   (__: Prims.squash (_v_state7 == Pulse.Lib.Task.Done \/ _v_state7 == Pulse.Lib.Task.Claimed))
;   (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Task.all_tasks_done (t :: ts') == Pulse.Lib.Task.all_tasks_done ts
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
      (@x15 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 Pulse.Lib.Task.task_t)
       (HasType @x3 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Task.task_state))
       (HasType @x7 Pulse.Lib.Task.task_state)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          (Pulse.Lib.Task.unclaimed (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6)))))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero Pulse.Lib.Task.task_state @x7 Pulse.Lib.Task.Done@tok)))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_8c9979bbf4b58979fc3e8b0fc14d3953 @x6))
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(1295,20-1295,68); use=Pulse.Lib.Task.fst(1295,20-1295,68)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(1295,20-1295,68); use=Pulse.Lib.Task.fst(1295,20-1295,68)
       (=
        (Pulse.Lib.Task.all_tasks_done (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))
        (Pulse.Lib.Task.all_tasks_done @x0))))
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (t: Pulse.Lib.Task.task_t) (ts': Prims.list Pulse.Lib.Task.task_t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts (t :: ts'))) (__: Prims.unit)
;   (_v_state7: FStar.Ghost.erased Pulse.Lib.Task.task_state) (st: Pulse.Lib.Task.task_state)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p st (Pulse.Lib.Task.unclaimed _v_state7)))
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p st Pulse.Lib.Task.Done))
;   (bb: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p bb true)) (__: Prims.unit).
;   _v_state7 == Pulse.Lib.Task.Done \/ _v_state7 == Pulse.Lib.Task.Claimed
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1292,12-1292,59): check_assert
; @Pulse.Lib.Task.fst(1292,12-1292,59): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1291,12-1291,58): check_assert
; @Pulse.Lib.Task.fst(1291,12-1291,58): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1290,12-1290,77): check_bind
; @Pulse.Lib.Task.fst(1290,12-1290,77): Tm_Bind
; @Pulse.Lib.Task.fst(1290,12-1290,77): check_assert
; @Pulse.Lib.Task.fst(1290,12-1290,77): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1290,12-1290,77): check_if
; @Pulse.Lib.Task.fst(1289,10-1306,11): Tm_If
; @Pulse.Lib.Task.fst(1287,17-1306,11): check_bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): Tm_Bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): check_tot_bind
; @Pulse.Lib.Task.fst(1287,17-1306,11): Tm_TotBind
; check_match
; @Pulse.Lib.Task.fst(1286,6-1323,7): Tm_Match
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_tot_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_TotBind
; @Pulse.Lib.Task.fst(1284,6-1284,42): check_assert
; @Pulse.Lib.Task.fst(1284,6-1284,42): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; check_match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_Match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 Pulse.Lib.Task.task_t)
       (HasType @x3 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Task.task_state))
       (HasType @x7 Pulse.Lib.Task.task_state)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          (Pulse.Lib.Task.unclaimed (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6)))))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero Pulse.Lib.Task.task_state @x7 Pulse.Lib.Task.Done@tok)))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(41,4-42,11); use=Pulse.Lib.Task.fst(1292,34-1292,57)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(1292,34-1292,38)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6) Pulse.Lib.Task.Done@tok)
       ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(1292,50-1292,57)
       (= (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6) Pulse.Lib.Task.Claimed@tok)))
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_kinding_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x2)))
    :qid refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named refinement_interpretation_Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
; haseq for Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1274,12-1274,14); use=Pulse.Lib.Task.fst(1274,12-1274,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x0))))
    :qid haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))
  :named haseqTm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c))

(declare-fun Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 (Term) Term)
; typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x0))
    :qid typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named typing_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1273,13); use=Pulse.Lib.Task.fst(1271,12-1273,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Task.all_state_pred @x1)
      (Pulse.Lib.Task.ite @x0 (Pulse.Lib.Task.all_tasks_done @x1) (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x1) @x0))
    :qid interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
  :named interpretation_Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0))
; ts': list task_t {labeled range_0 "Could not prove termination" (ts' << ts)}   -> fn        requires all_state_pred ts'        returns x : bool        ensures all_state_pred ts' ** ite x (all_tasks_done ts') emp
(declare-fun Tm_arrow_c118852df1e380867f0028f1cd541265 (Term) Term)
; kinding_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named kinding_Tm_arrow_c118852df1e380867f0028f1cd541265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_c118852df1e380867f0028f1cd541265))
; interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1271,12-1274,14); use=Pulse.Lib.Task.fst(1271,12-1274,14)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_cc992e2219e5ab2a8adcf7cad1d5cf6c @x1))
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.bool
           (Pulse.Lib.Task.all_state_pred @x2)
           (Tm_abs_795c5878a3b1d5f8e385c9ba25a951f0 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_c118852df1e380867f0028f1cd541265))
; Encoding query formula : forall (ts: Prims.list Pulse.Lib.Task.task_t)
;   (check_if_all_done:
;   (
;         ts':
;           Prims.list Pulse.Lib.Task.task_t
;             {FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (ts' << ts)}
;       -> fn
;            requires Pulse.Lib.Task.all_state_pred ts'
;            returns x : Prims.bool
;            ensures
;              Pulse.Lib.Task.all_state_pred ts' **
;              Pulse.Lib.Task.ite x (Pulse.Lib.Task.all_tasks_done ts') Pulse.Lib.Core.emp))
;   (t: Pulse.Lib.Task.task_t) (ts': Prims.list Pulse.Lib.Task.task_t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p ts (t :: ts'))) (__: Prims.unit)
;   (_v_state7: FStar.Ghost.erased Pulse.Lib.Task.task_state) (st: Pulse.Lib.Task.task_state)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p st (Pulse.Lib.Task.unclaimed _v_state7)))
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p st Pulse.Lib.Task.Claimed)).
;   Prims.l_False
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1321,10-1321,23): core_check_term_at_type
; @Pulse.Lib.Task.fst(1321,10-1321,23): st
; @Pulse.Lib.Task.fst(1321,10-1321,23): Tm_ST
; @Pulse.Lib.Task.fst(1321,10-1321,23): Tm_Return
; check_match
; @Pulse.Lib.Task.fst(1286,6-1323,7): Tm_Match
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): check_tot_bind
; @Pulse.Lib.Task.fst(1284,43-1323,7): Tm_TotBind
; @Pulse.Lib.Task.fst(1284,6-1284,42): check_assert
; @Pulse.Lib.Task.fst(1284,6-1284,42): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): check_bind
; @Pulse.Lib.Task.fst(1283,6-1323,7): Tm_Bind
; check_match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_Match
; @Pulse.Lib.Task.fst(1276,2-1325,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.check_if_all_done] (...)’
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
       (HasType @x0 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType @x1 (Tm_arrow_c118852df1e380867f0028f1cd541265 @x0))
       (HasType @x2 Pulse.Lib.Task.task_t)
       (HasType @x3 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x0
          (Prims.Cons U_zero Pulse.Lib.Task.task_t @x2 @x3))))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Task.task_state))
       (HasType @x7 Pulse.Lib.Task.task_state)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          (Pulse.Lib.Task.unclaimed (FStar.Ghost.reveal U_zero Pulse.Lib.Task.task_state @x6)))))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          Pulse.Lib.Task.task_state
          @x7
          Pulse.Lib.Task.Claimed@tok))))
      label_1)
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

; QUERY ID: (Pulse.Lib.Task.check_if_all_done, 8)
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
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (is: Pulse.Lib.Core.inames)
;   (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1339,2-1339,14): core_check_term_at_type
; @Pulse.Lib.Task.fst(1339,2-1339,14): st
; @Pulse.Lib.Task.fst(1339,2-1339,14): Tm_ST
; @Pulse.Lib.Task.fst(1339,2-1377,3): check_bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): check_bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1338,2-1338,26): check_assert
; @Pulse.Lib.Task.fst(1338,2-1338,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1338,2-1377,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.GhostSet.is_finite (Universe Term Term) Term)
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(26,4-26,13); use=Pulse.Lib.GhostSet.fsti(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.GhostSet.set @u0 @x1)))
     (HasType (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostSet.is_finite))
  :named typing_Pulse.Lib.GhostSet.is_finite))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (is: Pulse.Lib.Core.inames) (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop) (__: Prims.unit)
;   (_v_runnable6: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable6)) (done: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p done true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (Pulse.Lib.GhostSet.is_finite is))
;   (_ts16: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t)).
;   1.0R /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1357,4-1357,26): core_check_term_at_type
; @Pulse.Lib.Task.fst(1357,4-1357,26): st
; @Pulse.Lib.Task.fst(1357,4-1357,26): Tm_ST
; @Pulse.Lib.Task.fst(1357,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1356,4-1356,24): check_assert
; @Pulse.Lib.Task.fst(1356,4-1356,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1355,10-1355,18): check_assert
; @Pulse.Lib.Task.fst(1355,10-1355,18): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1354,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1354,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1354,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1354,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1353,4-1353,22): check_assert
; @Pulse.Lib.Task.fst(1353,4-1353,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1352,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1352,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1352,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1352,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1350,4-1350,48): check_assert
; @Pulse.Lib.Task.fst(1350,4-1350,48): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1345,4-1346,35): check_bind
; @Pulse.Lib.Task.fst(1345,4-1346,35): Tm_Bind
; @Pulse.Lib.Task.fst(1345,4-1346,35): check_assert
; @Pulse.Lib.Task.fst(1345,4-1346,35): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1345,4-1346,35): check_if
; @Pulse.Lib.Task.fst(1344,2-1377,3): Tm_If
; @Pulse.Lib.Task.fst(1342,29-1377,3): check_bind
; @Pulse.Lib.Task.fst(1342,29-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1342,29-1377,3): check_tot_bind
; @Pulse.Lib.Task.fst(1342,29-1377,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1340,44-1377,3): check_bind
; @Pulse.Lib.Task.fst(1340,44-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1340,44-1377,3): check_tot_bind
; @Pulse.Lib.Task.fst(1340,44-1377,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1340,2-1340,43): check_assert
; @Pulse.Lib.Task.fst(1340,2-1340,43): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1339,2-1377,3): check_bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): check_bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1338,2-1338,26): check_assert
; @Pulse.Lib.Task.fst(1338,2-1338,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1338,2-1377,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
      (@x15 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x6 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x6
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x8 Prims.bool)
       (HasType
        @x9
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x8 (BoxBool true))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 (Prims.squash (Pulse.Lib.GhostSet.is_finite U_zero Pulse.Lib.Core.iname @x1)))
       (HasType @x15 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t))))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot
         (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
         (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (is: Pulse.Lib.Core.inames) (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop) (__: Prims.unit)
;   (_v_runnable6: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable6)) (done: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p done true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (Pulse.Lib.GhostSet.is_finite is))
;   (_ts16: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t)) (__: Prims.unit)
;   (__: Prims.squash (_v_runnable6 == _ts16)).
;   Pulse.Lib.Task.list_anchor _v_runnable6 _v_runnable6
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1358,4-1358,33): st
; @Pulse.Lib.Task.fst(1358,4-1358,33): Tm_ST
; @Pulse.Lib.Task.fst(1358,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1358,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1358,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1358,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1357,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1356,4-1356,24): check_assert
; @Pulse.Lib.Task.fst(1356,4-1356,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1355,10-1355,18): check_assert
; @Pulse.Lib.Task.fst(1355,10-1355,18): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1354,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1354,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1354,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1354,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1353,4-1353,22): check_assert
; @Pulse.Lib.Task.fst(1353,4-1353,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1352,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1352,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1352,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1352,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): check_bind
; @Pulse.Lib.Task.fst(1351,4-1367,8): Tm_Bind
; @Pulse.Lib.Task.fst(1350,4-1350,48): check_assert
; @Pulse.Lib.Task.fst(1350,4-1350,48): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1345,4-1346,35): check_bind
; @Pulse.Lib.Task.fst(1345,4-1346,35): Tm_Bind
; @Pulse.Lib.Task.fst(1345,4-1346,35): check_assert
; @Pulse.Lib.Task.fst(1345,4-1346,35): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1345,4-1346,35): check_if
; @Pulse.Lib.Task.fst(1344,2-1377,3): Tm_If
; @Pulse.Lib.Task.fst(1342,29-1377,3): check_bind
; @Pulse.Lib.Task.fst(1342,29-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1342,29-1377,3): check_tot_bind
; @Pulse.Lib.Task.fst(1342,29-1377,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1340,44-1377,3): check_bind
; @Pulse.Lib.Task.fst(1340,44-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1340,44-1377,3): check_tot_bind
; @Pulse.Lib.Task.fst(1340,44-1377,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1340,2-1340,43): check_assert
; @Pulse.Lib.Task.fst(1340,2-1340,43): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1339,2-1377,3): check_bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): check_bind
; @Pulse.Lib.Task.fst(1339,2-1377,3): Tm_Bind
; @Pulse.Lib.Task.fst(1338,2-1338,26): check_assert
; @Pulse.Lib.Task.fst(1338,2-1338,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1338,2-1377,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x6 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x6
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x8 Prims.bool)
       (HasType
        @x9
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x8 (BoxBool true))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 (Prims.squash (Pulse.Lib.GhostSet.is_finite U_zero Pulse.Lib.Core.iname @x1)))
       (HasType @x15 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x16 Prims.unit)
       (HasType @x17 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x15)))
      ;; def=Pulse.Lib.Task.fst(214,4-1358,18); use=Pulse.Lib.Task.fst(246,50-1358,18)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(214,4-1358,18); use=Pulse.Lib.Task.fst(246,50-1358,18)
       (Valid
        ;; def=Pulse.Lib.Task.fst(214,4-1358,18); use=Pulse.Lib.Task.fst(246,50-1358,18)
        (ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.Lib.Task.list_anchor@tok U_zero) Pulse.Lib.Task.task_t)
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5)))))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable (Term) Term)
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(246,2-246,12); use=Pulse.Lib.Task.fst(246,2-246,12)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
     (Pulse.Lib.Task.Mkpool_st_@g_runnable @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0))
    :qid proj_equation_Pulse.Lib.Task.Mkpool_st_@g_runnable))
  :named proj_equation_Pulse.Lib.Task.Mkpool_st_@g_runnable))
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
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(246,2-246,12); use=Pulse.Lib.Task.fst(246,2-246,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.pool_st)
     (HasType
      (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
      (Pulse.Lib.AnchoredReference.ref
       (Prims.list U_zero Pulse.Lib.Task.task_t)
       (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
       (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable))
  :named typing_Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (is: Pulse.Lib.Core.inames) (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop) (__: Prims.unit)
;   (_v_runnable6: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable6)) (done: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p done true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (Pulse.Lib.GhostSet.is_finite is))
;   (_ts16: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t)) (__: Prims.unit)
;   (__: Prims.squash (_v_runnable6 == _ts16)).
;   1.0R /. 2.0R +. 0.5R >. 0.0R /\
;   Pulse.Lib.AnchoredReference.pts_to p.g_runnable _v_runnable6 ==
;   Pulse.Lib.AnchoredReference.pts_to p.g_runnable _v_runnable6
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x6 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x6
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x8 Prims.bool)
       (HasType
        @x9
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x8 (BoxBool true))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 (Prims.squash (Pulse.Lib.GhostSet.is_finite U_zero Pulse.Lib.Core.iname @x1)))
       (HasType @x15 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x16 Prims.unit)
       (HasType @x17 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x15)))
      ;; def=Pulse.Lib.Task.fst(210,4-1358,18); use=Pulse.Lib.Task.fst(239,4-1358,20)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Plus_Dot
           (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
           (BoxReal 0.5))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.Task.fst(210,4-1358,18); use=Pulse.Lib.Task.fst(239,4-1358,20)
       (or
        label_2
        ;; def=Pulse.Lib.Task.fst(210,4-1358,18); use=Pulse.Lib.Task.fst(239,4-1358,20)
        (=
         (Pulse.Lib.AnchoredReference.pts_to
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
          (FStar.Real.op_Plus_Dot
           (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
           (BoxReal 0.5))
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))
         (Pulse.Lib.AnchoredReference.pts_to
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
          (BoxReal 1.0)
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (is: Pulse.Lib.Core.inames) (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop) (__: Prims.unit)
;   (_v_runnable6: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable6)) (done: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p done true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (Pulse.Lib.GhostSet.is_finite is))
;   (_ts16: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t)) (__: Prims.unit)
;   (__: Prims.squash (_v_runnable6 == _ts16)) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Task.list_anchor _v_runnable6 _v_runnable6)) (__: Prims.unit).
;   Pulse.Lib.Task.all_tasks_done _ts16 == Pulse.Lib.Task.all_tasks_done _v_runnable6
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
      (@x17 Term)
      (@x18 Term)
      (@x19 Term)
      (@x20 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x6 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x6
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x8 Prims.bool)
       (HasType
        @x9
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x8 (BoxBool true))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 (Prims.squash (Pulse.Lib.GhostSet.is_finite U_zero Pulse.Lib.Core.iname @x1)))
       (HasType @x15 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x16 Prims.unit)
       (HasType @x17 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x15))
       (HasType @x18 Prims.unit)
       (HasType
        @x19
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_anchor@tok U_zero) Pulse.Lib.Task.task_t)
           (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x20 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(104,5-809,87); use=Pulse.Lib.Task.fst(30,27-1365,25)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(104,5-809,87); use=Pulse.Lib.Task.fst(30,27-1365,25)
       (=
        (Pulse.Lib.Task.all_tasks_done
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x15))
        (Pulse.Lib.Task.all_tasks_done
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5)))))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.GhostSet.is_finite_empty
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_empty; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fsti(30,30-30,52)
     (Valid
      ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fsti(30,30-30,52)
      (Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.empty @u0 @x1))))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_Pulse.Lib.GhostSet.is_finite_empty))
  :named lemma_Pulse.Lib.GhostSet.is_finite_empty))
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (is: Pulse.Lib.Core.inames) (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop) (__: Prims.unit)
;   (_v_runnable6: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable6)) (done: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p done true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (Pulse.Lib.GhostSet.is_finite is))
;   (_ts16: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t)) (__: Prims.unit)
;   (__: Prims.squash (_v_runnable6 == _ts16)) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Task.list_anchor _v_runnable6 _v_runnable6)).
;   Pulse.Lib.Task.all_state_pred _ts16 == Pulse.Lib.Task.all_state_pred _v_runnable6
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
      (@x17 Term)
      (@x18 Term)
      (@x19 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x6 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x6
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x8 Prims.bool)
       (HasType
        @x9
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x8 (BoxBool true))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 (Prims.squash (Pulse.Lib.GhostSet.is_finite U_zero Pulse.Lib.Core.iname @x1)))
       (HasType @x15 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x16 Prims.unit)
       (HasType @x17 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x15))
       (HasType @x18 Prims.unit)
       (HasType
        @x19
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_anchor@tok U_zero) Pulse.Lib.Task.task_t)
           (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5)))))
      ;; def=Pulse.Lib.Task.fst(104,5-809,87); use=Pulse.Lib.Task.fst(239,4-809,87)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(104,5-809,87); use=Pulse.Lib.Task.fst(239,4-809,87)
       (=
        (Pulse.Lib.Task.all_state_pred
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x15))
        (Pulse.Lib.Task.all_state_pred
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5)))))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (is: Pulse.Lib.Core.inames) (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop) (__: Prims.unit)
;   (_v_runnable6: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable6)) (done: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p done true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit).
;   1.0R /. 2.0R >. 0.0R /\
;   Pulse.Lib.AnchoredReference.pts_to p.g_runnable _v_runnable6 ==
;   Pulse.Lib.AnchoredReference.pts_to p.g_runnable _v_runnable6
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.try_await_pool] (...)’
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
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x6 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x6
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))
       (HasType @x8 Prims.bool)
       (HasType
        @x9
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x8 (BoxBool true))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(104,5-1353,21); use=Pulse.Lib.Task.fst(239,4-1353,21)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.Task.fst(104,5-1353,21); use=Pulse.Lib.Task.fst(239,4-1353,21)
       (or
        label_2
        ;; def=Pulse.Lib.Task.fst(104,5-1353,21); use=Pulse.Lib.Task.fst(239,4-1353,21)
        (=
         (Pulse.Lib.AnchoredReference.pts_to
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
          (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))
         (Pulse.Lib.AnchoredReference.pts_to
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
          (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
          (BoxReal 0.5)
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x5))))))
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

; QUERY ID: (Pulse.Lib.Task.try_await_pool, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= @x2 Tm_unit)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2)))
    :qid refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; haseq for Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0))))
    :qid haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
(declare-fun Tm_refine_6164d9b106667485d32a033534b8978a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
      (= @x2 (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2)))
    :qid refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
; haseq for Tm_refine_6164d9b106667485d32a033534b8978a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0))))
    :qid haseqTm_refine_6164d9b106667485d32a033534b8978a))
  :named haseqTm_refine_6164d9b106667485d32a033534b8978a))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (is: Pulse.Lib.Core.inames)
;   (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop)
;   (meas: Prims.unit)
;   (__: Prims.squash (meas == ()))
;   (__: Prims.bool)
;   (__: Prims.squash (__ == true)).
;   meas == ()
; Context: While encoding a query
; @dummy(0,0-0,0): check_intro_with_pure
; @Pulse.Lib.Task.fst(1389,9-1389,13): check_return
; @Pulse.Lib.Task.fst(1389,9-1389,13): Tm_Return
; @Pulse.Lib.Task.fst(1389,9-1389,13): check_while_condition
; @Pulse.Lib.Task.fst(1389,2-1395,3): while loop
; @Pulse.Lib.Task.fst(1389,2-1395,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Task.fst(1389,2-1396,17): check_bind
; @Pulse.Lib.Task.fst(1389,2-1396,17): Tm_Bind
; @Pulse.Lib.Task.fst(1389,2-1396,17): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.await_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x4))
       (HasType @x6 Prims.bool)
       (HasType @x7 (Tm_refine_6164d9b106667485d32a033534b8978a @x6)))
      (or label_1 (= @x4 Tm_unit)))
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

; QUERY ID: (Pulse.Lib.Task.await_pool, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_kinding_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= @x2 Tm_unit)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x2)))
    :qid refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named refinement_interpretation_Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
; haseq for Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x0))))
    :qid haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
  :named haseqTm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9))
(declare-fun Tm_refine_6164d9b106667485d32a033534b8978a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
      (= @x2 (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2)))
    :qid refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
; haseq for Tm_refine_6164d9b106667485d32a033534b8978a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0))))
    :qid haseqTm_refine_6164d9b106667485d32a033534b8978a))
  :named haseqTm_refine_6164d9b106667485d32a033534b8978a))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (is: Pulse.Lib.Core.inames)
;   (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop)
;   (meas: Prims.unit)
;   (__: Prims.squash (meas == ()))
;   (__: Prims.bool)
;   (__: Prims.squash (__ == true)).
;   __ == true
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1389,9-1389,13): check_intro_with_pure
; @Pulse.Lib.Task.fst(1389,9-1389,13): check_return
; @Pulse.Lib.Task.fst(1389,9-1389,13): Tm_Return
; @Pulse.Lib.Task.fst(1389,9-1389,13): check_while_condition
; @Pulse.Lib.Task.fst(1389,2-1395,3): while loop
; @Pulse.Lib.Task.fst(1389,2-1395,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Task.fst(1389,2-1396,17): check_bind
; @Pulse.Lib.Task.fst(1389,2-1396,17): Tm_Bind
; @Pulse.Lib.Task.fst(1389,2-1396,17): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.await_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_ebb8c0c1e7775e68aa7d8715c651fcf9 @x4))
       (HasType @x6 Prims.bool)
       (HasType @x7 (Tm_refine_6164d9b106667485d32a033534b8978a @x6)))
      ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(1389,9-1389,13); use=Pulse.Lib.Task.fst(1389,9-1389,13)
       (= @x6 (BoxBool true))))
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

; QUERY ID: (Pulse.Lib.Task.await_pool, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
  :named refinement_kinding_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x2))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= (FStar.Ghost.reveal U_zero Prims.unit @x2) Tm_unit)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x2)))
    :qid refinement_interpretation_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
  :named refinement_interpretation_Tm_refine_311b4ffd4c8c0a4aa396bec45584e001))
; haseq for Tm_refine_311b4ffd4c8c0a4aa396bec45584e001
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x0))))
    :qid haseqTm_refine_311b4ffd4c8c0a4aa396bec45584e001))
  :named haseqTm_refine_311b4ffd4c8c0a4aa396bec45584e001))

; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (is: Pulse.Lib.Core.inames)
;   (f: PulseCore.FractionalPermission.perm)
;   (q: Pulse.Lib.Core.slprop)
;   (__: Prims.unit)
;   (___6: FStar.Ghost.erased Prims.unit)
;   (__: Prims.squash (___6 == ()))
;   (__: Prims.squash Prims.l_False).
;   Prims.l_False
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1396,2-1396,16): core_check_term_at_type
; @Pulse.Lib.Task.fst(1396,2-1396,16): st
; @Pulse.Lib.Task.fst(1396,2-1396,16): Tm_ST
; @Pulse.Lib.Task.fst(1396,2-1396,16): Tm_Return
; @Pulse.Lib.Task.fst(1389,2-1396,17): check_bind
; @Pulse.Lib.Task.fst(1389,2-1396,17): Tm_Bind
; @Pulse.Lib.Task.fst(1389,2-1396,17): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.await_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Ghost.erased U_zero Prims.unit))
       (HasType @x6 (Tm_refine_311b4ffd4c8c0a4aa396bec45584e001 @x5))
       (HasType @x7 Tm_refine_f1ecc6ab6882a651504f328937700647))
      label_1)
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

; QUERY ID: (Pulse.Lib.Task.await_pool, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.AnchoredReference.pts_to_full (Term Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.SpinLock.lock_alive (Term Term Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mkpool_st__item__lk (Term) Term)
(declare-fun Pulse.Lib.Task.__proj__Mkpool_st__item__runnable (Term) Term)
(declare-fun Pulse.Lib.Task.lock_inv (Term Term) Term)
(declare-fun Pulse.Lib.Task.pool_alive (Term Term) Term)
(declare-fun Pulse.Lib.Task.pool_done (Term) Term)
(declare-fun Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 (Term) Term)
(declare-fun Tm_abs_66177a8fac3e74146ac133b39b3af0a9 (Term Term) Term)
; v_runnable: list task_t -> slprop
(declare-fun Tm_arrow_224481120e2b64f9267ead521b718c09 () Term)
; interpretation_Tm_arrow_224481120e2b64f9267ead521b718c09
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(160,17-161,8); use=Pulse.Lib.Task.fst(160,17-161,8)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_224481120e2b64f9267ead521b718c09)
     (and
      ;; def=Pulse.Lib.Task.fst(160,17-161,8); use=Pulse.Lib.Task.fst(160,17-161,8)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Prims.list U_zero Pulse.Lib.Task.task_t))
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_224481120e2b64f9267ead521b718c09.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_224481120e2b64f9267ead521b718c09))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_224481120e2b64f9267ead521b718c09))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_224481120e2b64f9267ead521b718c09))
; Equation for Pulse.Lib.Task.lock_inv
;;; Fact-ids: Name Pulse.Lib.Task.lock_inv; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(231,4-231,12); use=Pulse.Lib.Task.fst(231,4-231,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Task.lock_inv @x0 @x1)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Prims.list U_zero Pulse.Lib.Task.task_t)
      (Tm_abs_66177a8fac3e74146ac133b39b3af0a9 @x0 @x1)))
    :pattern ((Pulse.Lib.Task.lock_inv @x0 @x1))
    :qid defn_equation_Pulse.Lib.Task.lock_inv))
  :named defn_equation_Pulse.Lib.Task.lock_inv))
; Equation for Pulse.Lib.Task.pool_done
;;; Fact-ids: Name Pulse.Lib.Task.pool_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(808,4-808,13); use=Pulse.Lib.Task.fst(808,4-808,13)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.pool_done @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Prims.list U_zero Pulse.Lib.Task.task_t)
      (Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 @x0)))
    :pattern ((Pulse.Lib.Task.pool_done @x0))
    :qid defn_equation_Pulse.Lib.Task.pool_done))
  :named defn_equation_Pulse.Lib.Task.pool_done))
; Equation for Pulse.Lib.Task.lock_inv
;;; Fact-ids: Name Pulse.Lib.Task.lock_inv; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(231,4-231,12); use=Pulse.Lib.Task.fst(231,4-231,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (Pulse.Lib.Task.lock_inv @x0 @x1))
     ;; def=Pulse.Lib.Task.fst(236,2-241,29); use=Pulse.Lib.Task.fst(236,2-241,29)
     (Valid
      ;; def=Pulse.Lib.Task.fst(236,2-241,29); use=Pulse.Lib.Task.fst(236,2-241,29)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Prims.list U_zero Pulse.Lib.Task.task_t)
       (Tm_abs_66177a8fac3e74146ac133b39b3af0a9 @x0 @x1))))
    :pattern ((Pulse.Lib.Task.lock_inv @x0 @x1))
    :qid equation_Pulse.Lib.Task.lock_inv))
  :named equation_Pulse.Lib.Task.lock_inv))
; Equation for Pulse.Lib.Task.pool_alive
;;; Fact-ids: Name Pulse.Lib.Task.pool_alive; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(253,4-253,14); use=Pulse.Lib.Task.fst(253,4-253,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Task.pool_alive @x0 @x1)
     (Pulse.Lib.SpinLock.lock_alive
      (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x1)
      (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0))
      (Pulse.Lib.Task.lock_inv
       (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x1)
       (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x1))))
    :pattern ((Pulse.Lib.Task.pool_alive @x0 @x1))
    :qid equation_Pulse.Lib.Task.pool_alive))
  :named equation_Pulse.Lib.Task.pool_alive))
; Equation for Pulse.Lib.Task.pool_done
;;; Fact-ids: Name Pulse.Lib.Task.pool_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(808,4-808,13); use=Pulse.Lib.Task.fst(808,4-808,13)
  (forall ((@x0 Term))
   (! (=
     (Valid (Pulse.Lib.Task.pool_done @x0))
     ;; def=Pulse.Lib.Task.fst(809,2-809,87); use=Pulse.Lib.Task.fst(809,2-809,87)
     (Valid
      ;; def=Pulse.Lib.Task.fst(809,2-809,87); use=Pulse.Lib.Task.fst(809,2-809,87)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Prims.list U_zero Pulse.Lib.Task.task_t)
       (Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 @x0))))
    :pattern ((Pulse.Lib.Task.pool_done @x0))
    :qid equation_Pulse.Lib.Task.pool_done))
  :named equation_Pulse.Lib.Task.pool_done))
; interpretation_Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4
;;; Fact-ids: Name Pulse.Lib.Task.pool_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(809,14-809,87); use=Pulse.Lib.Task.fst(809,14-809,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.AnchoredReference.pts_to
       (Prims.list U_zero Pulse.Lib.Task.task_t)
       (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
       (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
       (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x1)
       (BoxReal 0.5)
       @x0)
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.Task.all_state_pred @x0)
       (Pulse.Lib.Task.all_tasks_done @x0))))
    :pattern ((ApplyTT (Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 @x1) @x0))
    :qid interpretation_Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4))
  :named interpretation_Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4))
; interpretation_Tm_abs_66177a8fac3e74146ac133b39b3af0a9
;;; Fact-ids: Name Pulse.Lib.Task.lock_inv; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(239,4-241,29); use=Pulse.Lib.Task.fst(239,4-241,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_66177a8fac3e74146ac133b39b3af0a9 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
            (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
           (Prims.list U_zero Pulse.Lib.Task.task_t))
          (Pulse.Lib.Box.has_pts_to_box (Prims.list U_zero Pulse.Lib.Task.task_t)))
         @x1)
        (BoxReal 1.0))
       @x0)
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.AnchoredReference.pts_to_full
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
        @x2
        (BoxReal 1.0)
        @x0)
       (Pulse.Lib.Task.all_state_pred @x0))))
    :pattern ((ApplyTT (Tm_abs_66177a8fac3e74146ac133b39b3af0a9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_66177a8fac3e74146ac133b39b3af0a9))
  :named interpretation_Tm_abs_66177a8fac3e74146ac133b39b3af0a9))
; kinding_Tm_arrow_224481120e2b64f9267ead521b718c09
;;; Fact-ids: Name Pulse.Lib.Task.all_state_pred; Namespace Pulse.Lib.Task
(assert
 (! (HasType
   Tm_arrow_224481120e2b64f9267ead521b718c09
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_224481120e2b64f9267ead521b718c09))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkpool_st__item__lk; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(248,2-248,4); use=Pulse.Lib.Task.fst(248,2-248,4)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0) (Pulse.Lib.Task.Mkpool_st_@lk @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0))
    :qid proj_equation_Pulse.Lib.Task.Mkpool_st_@lk))
  :named proj_equation_Pulse.Lib.Task.Mkpool_st_@lk))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkpool_st__item__runnable; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(245,2-245,10); use=Pulse.Lib.Task.fst(245,2-245,10)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0)
     (Pulse.Lib.Task.Mkpool_st_@runnable @x0))
    :pattern ((Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0))
    :qid proj_equation_Pulse.Lib.Task.Mkpool_st_@runnable))
  :named proj_equation_Pulse.Lib.Task.Mkpool_st_@runnable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.pts_to_full; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(33,4-33,15); use=Pulse.Lib.AnchoredReference.fsti(33,4-33,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1))
      (HasType @x3 (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
      (HasType @x4 PulseCore.FractionalPermission.perm)
      (HasType @x5 @x0))
     (HasType
      (Pulse.Lib.AnchoredReference.pts_to_full @x0 @x1 @x2 @x3 @x4 @x5)
      Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :pattern ((Pulse.Lib.AnchoredReference.pts_to_full @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.AnchoredReference.pts_to_full))
  :named typing_Pulse.Lib.AnchoredReference.pts_to_full))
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
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkpool_st__item__lk; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(248,2-248,4); use=Pulse.Lib.Task.fst(248,2-248,4)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.pool_st)
     (HasType (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0) Pulse.Lib.SpinLock.lock))
    :pattern ((Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mkpool_st__item__lk))
  :named typing_Pulse.Lib.Task.__proj__Mkpool_st__item__lk))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.__proj__Mkpool_st__item__runnable; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(245,2-245,10); use=Pulse.Lib.Task.fst(245,2-245,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.pool_st)
     (HasType
      (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0)
      (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t))))
    :pattern ((Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0))
    :qid typing_Pulse.Lib.Task.__proj__Mkpool_st__item__runnable))
  :named typing_Pulse.Lib.Task.__proj__Mkpool_st__item__runnable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.lock_inv; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(231,4-231,12); use=Pulse.Lib.Task.fst(231,4-231,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
      (HasType
       @x1
       (Pulse.Lib.AnchoredReference.ref
        (Prims.list U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
        (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t))))
     (HasType (Pulse.Lib.Task.lock_inv @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.lock_inv @x0 @x1))
    :qid typing_Pulse.Lib.Task.lock_inv))
  :named typing_Pulse.Lib.Task.lock_inv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.pool_alive; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(253,4-253,14); use=Pulse.Lib.Task.fst(253,4-253,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 PulseCore.FractionalPermission.perm) (HasType @x1 Pulse.Lib.Task.pool))
     (HasType (Pulse.Lib.Task.pool_alive @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.pool_alive @x0 @x1))
    :qid typing_Pulse.Lib.Task.pool_alive))
  :named typing_Pulse.Lib.Task.pool_alive))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.pool_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(808,4-808,13); use=Pulse.Lib.Task.fst(808,4-808,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.pool)
     (HasType (Pulse.Lib.Task.pool_done @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.pool_done @x0))
    :qid typing_Pulse.Lib.Task.pool_done))
  :named typing_Pulse.Lib.Task.pool_done))
; typing_Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4
;;; Fact-ids: Name Pulse.Lib.Task.pool_done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(809,14-809,87); use=Pulse.Lib.Task.fst(809,14-809,87)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 @x0)
     Tm_arrow_224481120e2b64f9267ead521b718c09)
    :pattern ((Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4 @x0))
    :qid typing_Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4))
  :named typing_Tm_abs_2e95863dacf4e7fae2a3568e5a51c6c4))
; typing_Tm_abs_66177a8fac3e74146ac133b39b3af0a9
;;; Fact-ids: Name Pulse.Lib.Task.lock_inv; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(239,4-241,29); use=Pulse.Lib.Task.fst(239,4-241,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_66177a8fac3e74146ac133b39b3af0a9 @x0 @x1)
     Tm_arrow_224481120e2b64f9267ead521b718c09)
    :pattern ((Tm_abs_66177a8fac3e74146ac133b39b3af0a9 @x0 @x1))
    :qid typing_Tm_abs_66177a8fac3e74146ac133b39b3af0a9))
  :named typing_Tm_abs_66177a8fac3e74146ac133b39b3af0a9))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_789084135b42d92c506d48658598ed51 (Term) Term)
; typing_Tm_abs_789084135b42d92c506d48658598ed51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1403,11-1403,22); use=Pulse.Lib.Task.fst(1403,11-1403,22)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_789084135b42d92c506d48658598ed51 @x0)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_789084135b42d92c506d48658598ed51 @x0))
    :qid typing_Tm_abs_789084135b42d92c506d48658598ed51))
  :named typing_Tm_abs_789084135b42d92c506d48658598ed51))
; interpretation_Tm_abs_789084135b42d92c506d48658598ed51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1403,11-1403,22); use=Pulse.Lib.Task.fst(1403,11-1403,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_789084135b42d92c506d48658598ed51 @x1) @x0) (Pulse.Lib.Task.pool_done @x1))
    :pattern ((ApplyTT (Tm_abs_789084135b42d92c506d48658598ed51 @x1) @x0))
    :qid interpretation_Tm_abs_789084135b42d92c506d48658598ed51))
  :named interpretation_Tm_abs_789084135b42d92c506d48658598ed51))
; p': pool   -> divergent fn        requires pool_alive p'        ensures pool_done p'
(declare-fun Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90 () Term)
; kinding_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90 (Tm_type U_zero))
  :named kinding_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
     (and
      ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Task.pool)
         (HasType
          (ApplyTT @x0 @x1)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.Task.pool_alive (BoxReal 1.0) @x1)
           (Tm_abs_789084135b42d92c506d48658598ed51 @x1))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (teardown_pool:
;   (p': Pulse.Lib.Task.pool
;       -> divergent fn
;            requires Pulse.Lib.Task.pool_alive p'
;            ensures Pulse.Lib.Task.pool_done p')).
;   1.0R /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1406,2-1406,14): core_check_term_at_type
; @Pulse.Lib.Task.fst(1406,2-1406,14): st
; @Pulse.Lib.Task.fst(1406,2-1406,14): Tm_ST
; @Pulse.Lib.Task.fst(1406,2-1432,3): check_bind
; @Pulse.Lib.Task.fst(1406,2-1432,3): Tm_Bind
; @Pulse.Lib.Task.fst(1406,2-1432,3): check_bind
; @Pulse.Lib.Task.fst(1406,2-1432,3): Tm_Bind
; @Pulse.Lib.Task.fst(1405,2-1405,23): check_assert
; @Pulse.Lib.Task.fst(1405,2-1405,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1405,2-1432,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.teardown_pool] (...)’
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
      (and (HasType @x0 Pulse.Lib.Task.pool) (HasType @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot
         (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
         (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.teardown_pool, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_789084135b42d92c506d48658598ed51 (Term) Term)
; typing_Tm_abs_789084135b42d92c506d48658598ed51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1403,11-1403,22); use=Pulse.Lib.Task.fst(1403,11-1403,22)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_789084135b42d92c506d48658598ed51 @x0)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_789084135b42d92c506d48658598ed51 @x0))
    :qid typing_Tm_abs_789084135b42d92c506d48658598ed51))
  :named typing_Tm_abs_789084135b42d92c506d48658598ed51))
; interpretation_Tm_abs_789084135b42d92c506d48658598ed51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1403,11-1403,22); use=Pulse.Lib.Task.fst(1403,11-1403,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_789084135b42d92c506d48658598ed51 @x1) @x0) (Pulse.Lib.Task.pool_done @x1))
    :pattern ((ApplyTT (Tm_abs_789084135b42d92c506d48658598ed51 @x1) @x0))
    :qid interpretation_Tm_abs_789084135b42d92c506d48658598ed51))
  :named interpretation_Tm_abs_789084135b42d92c506d48658598ed51))
; p': pool   -> divergent fn        requires pool_alive p'        ensures pool_done p'
(declare-fun Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90 () Term)
; kinding_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90 (Tm_type U_zero))
  :named kinding_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
     (and
      ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Task.pool)
         (HasType
          (ApplyTT @x0 @x1)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.Task.pool_alive (BoxReal 1.0) @x1)
           (Tm_abs_789084135b42d92c506d48658598ed51 @x1))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (teardown_pool:
;   (p': Pulse.Lib.Task.pool
;       -> divergent fn
;            requires Pulse.Lib.Task.pool_alive p'
;            ensures Pulse.Lib.Task.pool_done p')) (__: Prims.unit)
;   (_v_runnable4: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable4)) (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.AnchoredReference.pts_to p.g_runnable _v_runnable4 ==
;   Pulse.Lib.AnchoredReference.pts_to p.g_runnable _v_runnable4
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.teardown_pool] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
       (HasType @x2 Prims.unit)
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x4 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x4
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x3))))
       (HasType @x6 Prims.bool)
       (HasType
        @x7
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x6 (BoxBool true))))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(210,4-1419,39); use=Pulse.Lib.Task.fst(30,27-1419,39)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(210,4-1419,39); use=Pulse.Lib.Task.fst(30,27-1419,39)
       (=
        (Pulse.Lib.AnchoredReference.pts_to
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
         (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x3))
        (Pulse.Lib.AnchoredReference.pts_to
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)
         (BoxReal 0.5)
         (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x3)))))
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

; QUERY ID: (Pulse.Lib.Task.teardown_pool, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_789084135b42d92c506d48658598ed51 (Term) Term)
; typing_Tm_abs_789084135b42d92c506d48658598ed51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1403,11-1403,22); use=Pulse.Lib.Task.fst(1403,11-1403,22)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_789084135b42d92c506d48658598ed51 @x0)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_789084135b42d92c506d48658598ed51 @x0))
    :qid typing_Tm_abs_789084135b42d92c506d48658598ed51))
  :named typing_Tm_abs_789084135b42d92c506d48658598ed51))
; interpretation_Tm_abs_789084135b42d92c506d48658598ed51
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1403,11-1403,22); use=Pulse.Lib.Task.fst(1403,11-1403,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_789084135b42d92c506d48658598ed51 @x1) @x0) (Pulse.Lib.Task.pool_done @x1))
    :pattern ((ApplyTT (Tm_abs_789084135b42d92c506d48658598ed51 @x1) @x0))
    :qid interpretation_Tm_abs_789084135b42d92c506d48658598ed51))
  :named interpretation_Tm_abs_789084135b42d92c506d48658598ed51))
; p': pool   -> divergent fn        requires pool_alive p'        ensures pool_done p'
(declare-fun Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90 () Term)
; kinding_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90 (Tm_type U_zero))
  :named kinding_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
     (and
      ;; def=Pulse.Lib.Task.fst(1401,5-1403,22); use=Pulse.Lib.Task.fst(1401,5-1403,22)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Task.pool)
         (HasType
          (ApplyTT @x0 @x1)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.Task.pool_alive (BoxReal 1.0) @x1)
           (Tm_abs_789084135b42d92c506d48658598ed51 @x1))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (teardown_pool:
;   (p': Pulse.Lib.Task.pool
;       -> divergent fn
;            requires Pulse.Lib.Task.pool_alive p'
;            ensures Pulse.Lib.Task.pool_done p')) (__: Prims.unit)
;   (_v_runnable4: FStar.Ghost.erased (Prims.list Pulse.Lib.Task.task_t))
;   (runnable: Prims.list Pulse.Lib.Task.task_t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p runnable _v_runnable4)) (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.SpinLock.lock_alive p.lk (Pulse.Lib.Task.lock_inv p.runnable p.g_runnable) ==
;   Pulse.Lib.SpinLock.lock_alive p.lk (Pulse.Lib.Task.lock_inv p.runnable p.g_runnable)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.teardown_pool] (...)’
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
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 Tm_arrow_00002483a8f3fa9bea2a0f0040ab0b90)
       (HasType @x2 Prims.unit)
       (HasType @x3 (FStar.Ghost.erased U_zero (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType @x4 (Prims.list U_zero Pulse.Lib.Task.task_t))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Prims.list U_zero Pulse.Lib.Task.task_t)
          @x4
          (FStar.Ghost.reveal U_zero (Prims.list U_zero Pulse.Lib.Task.task_t) @x3))))
       (HasType @x6 Prims.bool)
       (HasType
        @x7
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x6 (BoxBool true))))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(231,4-1424,31); use=Pulse.Lib.Task.fst(1405,21-1424,31)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(231,4-1424,31); use=Pulse.Lib.Task.fst(1405,21-1424,31)
       (=
        (Pulse.Lib.SpinLock.lock_alive
         (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0)
         (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
         (Pulse.Lib.Task.lock_inv
          (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0)
          (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)))
        (Pulse.Lib.SpinLock.lock_alive
         (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0)
         (BoxReal 0.5)
         (Pulse.Lib.Task.lock_inv
          (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0)
          (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0))))))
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

; QUERY ID: (Pulse.Lib.Task.teardown_pool, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (e: PulseCore.FractionalPermission.perm) (__: Prims.unit).
;   e /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fsti(102,10-103,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Task.fsti(97,0-103,35): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (e: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;     (* - Could not prove post-condition *)
;     e /. 2.0R >. 0.0R /\
;     (forall (return_val: PulseCore.FractionalPermission.perm).
;         return_val == e /. 2.0R ==>
;         (forall (any_result: Pulse.Lib.Core.slprop).
;             Pulse.Lib.Task.pool_alive p == any_result ==> e /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Task.share_alive’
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
   ;; def=Pulse.Lib.Task.fsti(97,0-103,35); use=Pulse.Lib.Task.fsti(97,0-103,35)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Pulse.Lib.Task.pool)
      ;; def=Pulse.Lib.Task.fsti(99,5-103,20); use=Pulse.Lib.Task.fsti(99,5-103,20)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 PulseCore.FractionalPermission.perm) (HasType @x2 Prims.unit))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Task.fsti(102,10-103,20)
         (and
          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(102,25-102,27)
          (or
           label_1
           ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(102,25-102,27)
           (Valid
            ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(102,25-102,27)
            (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0))))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Task.fsti(102,10-103,20)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 PulseCore.FractionalPermission.perm)
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Task.fsti(102,10-103,20)
              (= @x3 (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Task.fsti(102,10-103,20)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Task.fsti(102,10-103,20)
                 (= (Pulse.Lib.Task.pool_alive (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) @x0) @x4))
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(103,25-103,27)
                (or
                 label_2
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(102,10-103,20)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(102,10-103,20)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))
                   (BoxReal 0.0)))))
               :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Task.share_alive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (f: PulseCore.FractionalPermission.perm) (__: Prims.unit).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1440,10-1441,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Task.fst(1443,2-1446,35): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.share_alive] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.share_alive, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (f: PulseCore.FractionalPermission.perm). f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1444,2-1444,26): core_check_term_at_type
; @Pulse.Lib.Task.fst(1444,2-1444,34): st
; @Pulse.Lib.Task.fst(1444,2-1444,34): Tm_ST
; @Pulse.Lib.Task.fst(1444,2-1446,35): check_bind
; @Pulse.Lib.Task.fst(1444,2-1446,35): Tm_Bind
; @Pulse.Lib.Task.fst(1444,2-1446,35): check_bind
; @Pulse.Lib.Task.fst(1444,2-1446,35): Tm_Bind
; @Pulse.Lib.Task.fst(1443,2-1443,26): check_assert
; @Pulse.Lib.Task.fst(1443,2-1443,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1443,2-1446,35): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.share_alive] (...)’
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
      (and (HasType @x0 Pulse.Lib.Task.pool) (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.share_alive, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (e: PulseCore.FractionalPermission.perm). e /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fsti(109,11-110,21): check_term_with_expected_type_and_effect
; check_slprop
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Pulse.Lib.Task.pool) (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (e: PulseCore.FractionalPermission.perm).
;     e /. 2.0R >. 0.0R /\
;     (forall (return_val: PulseCore.FractionalPermission.perm).
;         return_val == e /. 2.0R ==>
;         (forall (any_result: Pulse.Lib.Core.slprop).
;             Pulse.Lib.Task.pool_alive p == any_result ==> e /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Task.gather_alive’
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
   ;; def=Pulse.Lib.Task.fsti(105,0-111,25); use=Pulse.Lib.Task.fsti(105,0-111,25)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Pulse.Lib.Task.pool)
      ;; def=Pulse.Lib.Task.fsti(107,5-111,20); use=Pulse.Lib.Task.fsti(107,5-111,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Task.fsti(108,5-111,20)
         (and
          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(109,26-109,28)
          (or
           label_1
           ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(109,26-109,28)
           (Valid
            ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(109,26-109,28)
            (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0))))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Task.fsti(108,5-111,20)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 PulseCore.FractionalPermission.perm)
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Task.fsti(108,5-111,20)
              (= @x2 (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Task.fsti(108,5-111,20)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Task.fsti(108,5-111,20)
                 (= (Pulse.Lib.Task.pool_alive (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) @x0) @x3))
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(110,26-110,28)
                (or
                 label_2
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(110,26-110,28)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Task.fsti(110,26-110,28)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))
                   (BoxReal 0.0)))))
               :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Task.gather_alive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (f: PulseCore.FractionalPermission.perm). f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1453,11-1454,21): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.gather_alive] (...)’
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
      (and (HasType @x0 Pulse.Lib.Task.pool) (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.gather_alive, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (f: PulseCore.FractionalPermission.perm). f /. 2.0R /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1459,2-1459,27): core_check_term_at_type
; @Pulse.Lib.Task.fst(1459,2-1459,35): st
; @Pulse.Lib.Task.fst(1459,2-1459,35): Tm_ST
; @Pulse.Lib.Task.fst(1459,2-1460,25): check_bind
; @Pulse.Lib.Task.fst(1459,2-1460,25): Tm_Bind
; @Pulse.Lib.Task.fst(1459,2-1460,25): check_bind
; @Pulse.Lib.Task.fst(1459,2-1460,25): Tm_Bind
; @Pulse.Lib.Task.fst(1458,2-1458,36): check_assert
; @Pulse.Lib.Task.fst(1458,2-1458,36): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1457,2-1457,36): check_assert
; @Pulse.Lib.Task.fst(1457,2-1457,36): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1457,2-1460,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.gather_alive] (...)’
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
      (and (HasType @x0 Pulse.Lib.Task.pool) (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot
         (FStar.Real.op_Slash_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 2.0))
         (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.gather_alive, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Task.pool) (f: PulseCore.FractionalPermission.perm) (__: Prims.unit).
;   f /. 2.0R /. 2.0R +. f /. 2.0R /. 2.0R >. 0.0R /\
;   Pulse.Lib.SpinLock.lock_alive p.lk (Pulse.Lib.Task.lock_inv p.runnable p.g_runnable) ==
;   Pulse.Lib.SpinLock.lock_alive p.lk (Pulse.Lib.Task.lock_inv p.runnable p.g_runnable)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.gather_alive] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(231,4-1460,23); use=Pulse.Lib.Task.fst(254,2-1460,23)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Plus_Dot
           (FStar.Real.op_Slash_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 2.0))
           (FStar.Real.op_Slash_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 2.0)))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.Task.fst(231,4-1460,23); use=Pulse.Lib.Task.fst(254,2-1460,23)
       (or
        label_2
        ;; def=Pulse.Lib.Task.fst(231,4-1460,23); use=Pulse.Lib.Task.fst(254,2-1460,23)
        (=
         (Pulse.Lib.SpinLock.lock_alive
          (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0)
          (FStar.Real.op_Plus_Dot
           (FStar.Real.op_Slash_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 2.0))
           (FStar.Real.op_Slash_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 2.0)))
          (Pulse.Lib.Task.lock_inv
           (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0)
           (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)))
         (Pulse.Lib.SpinLock.lock_alive
          (Pulse.Lib.Task.__proj__Mkpool_st__item__lk @x0)
          (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))
          (Pulse.Lib.Task.lock_inv
           (Pulse.Lib.Task.__proj__Mkpool_st__item__runnable @x0)
           (Pulse.Lib.Task.__proj__Mkpool_st__item__g_runnable @x0)))))))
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

; QUERY ID: (Pulse.Lib.Task.gather_alive, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.pos () Term)
(declare-fun Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
; interpretation_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d
;;; Fact-ids: Name Pulse.Lib.Core.fork_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,98-660,101); use=Pulse.Lib.Core.fsti(660,98-660,101)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d @x0) (Pulse.Lib.Core.emp Dummy_value))
    :pattern ((ApplyTT Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d @x0))
    :qid interpretation_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
  :named interpretation_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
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
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; typing_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d
;;; Fact-ids: Name Pulse.Lib.Core.fork_core; Namespace Pulse.Lib.Core
(assert
 (! (HasType Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
  :named typing_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_91c6957de56a7fe0a004a0e60a5030ba (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
       (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2)))
    :qid refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; haseq for Tm_refine_91c6957de56a7fe0a004a0e60a5030ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0)))
     (Valid (Prims.hasEq U_zero Prims.pos)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0))))
    :qid haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))


; n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_f29d835387efde20d4eacc9e85441263 (Term Term Term) Term)
; kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x2 @x3 @x4)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x1))
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.unit
           (Pulse.Lib.Task.pool_alive @x2 @x3)
           Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x2 @x3)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_4186a68089d1b7d6c0b23d1393818eba (Term Term) Term)
; kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x2 @x3)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; p': pool -> n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 (Term) Term)
; kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Task.pool)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (f: PulseCore.FractionalPermission.perm)
;   (n: Prims.pos)
;   (spawn_workers:
;   (
;         p': Pulse.Lib.Task.pool ->
;         n':
;           Prims.pos{FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (n' << n)}
;       -> fn
;            requires Pulse.Lib.Task.pool_alive p'
;            ensures Pulse.Lib.Core.emp)).
;   Prims.hasEq Prims.pos
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1485,8-1485,9): check_term_with_expected_type_and_effect
; @Pulse.Lib.Task.fst(1486,4-1486,18): check_if
; @Pulse.Lib.Task.fst(1485,2-1491,3): Tm_If
; @Pulse.Lib.Task.fst(1485,2-1491,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.spawn_workers] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Prims.pos)
       (HasType @x3 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2)))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Prims.hasEq U_zero Prims.pos))))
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

; QUERY ID: (Pulse.Lib.Task.spawn_workers, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equality (Term Term Term) Term)
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_91c6957de56a7fe0a004a0e60a5030ba (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
       (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2)))
    :qid refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; haseq for Tm_refine_91c6957de56a7fe0a004a0e60a5030ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0)))
     (Valid (Prims.hasEq U_zero Prims.pos)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0))))
    :qid haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))


; n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_f29d835387efde20d4eacc9e85441263 (Term Term Term) Term)
; kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x2 @x3 @x4)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x1))
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.unit
           (Pulse.Lib.Task.pool_alive @x2 @x3)
           Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x2 @x3)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_4186a68089d1b7d6c0b23d1393818eba (Term Term) Term)
; kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x2 @x3)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; p': pool -> n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 (Term) Term)
; kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Task.pool)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
(declare-fun Tm_refine_a286682057dc8da3c5e00381c6f12054 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a286682057dc8da3c5e00381c6f12054))
  :named refinement_kinding_Tm_refine_a286682057dc8da3c5e00381c6f12054))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= (Prims.op_Equality Prims.pos @x2 (BoxInt 1)) (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x2)))
    :qid refinement_interpretation_Tm_refine_a286682057dc8da3c5e00381c6f12054))
  :named refinement_interpretation_Tm_refine_a286682057dc8da3c5e00381c6f12054))
; haseq for Tm_refine_a286682057dc8da3c5e00381c6f12054
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0))))
    :qid haseqTm_refine_a286682057dc8da3c5e00381c6f12054))
  :named haseqTm_refine_a286682057dc8da3c5e00381c6f12054))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (f: PulseCore.FractionalPermission.perm)
;   (n: Prims.pos)
;   (spawn_workers:
;   (
;         p': Pulse.Lib.Task.pool ->
;         n':
;           Prims.pos{FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (n' << n)}
;       -> fn
;            requires Pulse.Lib.Task.pool_alive p'
;            ensures Pulse.Lib.Core.emp))
;   (_if_hyp: Prims.squash (n = 1 == false))
;   (__: Prims.unit).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1489,4-1489,18): core_check_term_at_type
; @Pulse.Lib.Task.fst(1489,4-1489,18): st
; @Pulse.Lib.Task.fst(1489,4-1489,18): Tm_ST
; @Pulse.Lib.Task.fst(1489,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1489,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1489,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1489,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): check_assert
; @Pulse.Lib.Task.fst(1488,4-1490,28): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1486,4-1486,18): check_if
; @Pulse.Lib.Task.fst(1485,2-1491,3): Tm_If
; @Pulse.Lib.Task.fst(1485,2-1491,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.spawn_workers] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Prims.pos)
       (HasType @x3 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2))
       (HasType @x4 (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x2))
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Task.spawn_workers, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Subtraction (Term Term) Term)
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_91c6957de56a7fe0a004a0e60a5030ba (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      (Valid
       ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
       (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2)))
    :qid refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; haseq for Tm_refine_91c6957de56a7fe0a004a0e60a5030ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0)))
     (Valid (Prims.hasEq U_zero Prims.pos)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0))))
    :qid haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))


; n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_f29d835387efde20d4eacc9e85441263 (Term Term Term) Term)
; kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named kinding_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x2 @x3 @x4)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x1))
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.unit
           (Pulse.Lib.Task.pool_alive @x2 @x3)
           Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x2 @x3)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_f29d835387efde20d4eacc9e85441263))
; n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_4186a68089d1b7d6c0b23d1393818eba (Term Term) Term)
; kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named kinding_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x2 @x3)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_f29d835387efde20d4eacc9e85441263 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_4186a68089d1b7d6c0b23d1393818eba))
; p': pool -> n': pos{labeled range_0 "Could not prove termination" (n' << n)}   -> fn        requires pool_alive p'        ensures emp
(declare-fun Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 (Term) Term)
; kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named kinding_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2)))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
; interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x1))
     (and
      ;; def=Pulse.Lib.Task.fst(1479,7-1483,13); use=Pulse.Lib.Task.fst(1479,7-1483,13)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Task.pool)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_4186a68089d1b7d6c0b23d1393818eba @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x1)))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_b4dbb7d4a4949931eff386aa84f07250))
(declare-fun Tm_refine_a286682057dc8da3c5e00381c6f12054 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (HasType (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a286682057dc8da3c5e00381c6f12054))
  :named refinement_kinding_Tm_refine_a286682057dc8da3c5e00381c6f12054))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= (Prims.op_Equality Prims.pos @x2 (BoxInt 1)) (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x2)))
    :qid refinement_interpretation_Tm_refine_a286682057dc8da3c5e00381c6f12054))
  :named refinement_interpretation_Tm_refine_a286682057dc8da3c5e00381c6f12054))
; haseq for Tm_refine_a286682057dc8da3c5e00381c6f12054
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x0))))
    :qid haseqTm_refine_a286682057dc8da3c5e00381c6f12054))
  :named haseqTm_refine_a286682057dc8da3c5e00381c6f12054))
; Encoding query formula : forall (p: Pulse.Lib.Task.pool)
;   (f: PulseCore.FractionalPermission.perm)
;   (n: Prims.pos)
;   (spawn_workers:
;   (
;         p': Pulse.Lib.Task.pool ->
;         n':
;           Prims.pos{FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (n' << n)}
;       -> fn
;            requires Pulse.Lib.Task.pool_alive p'
;            ensures Pulse.Lib.Core.emp))
;   (_if_hyp: Prims.squash (n = 1 == false))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   n - 1 > 0 /\ FStar.Range.labeled FStar.Range.range_0 "Could not prove termination" (n - 1 << n)
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1490,4-1490,17): core_check_term_at_type
; @Pulse.Lib.Task.fst(1490,4-1490,27): st
; @Pulse.Lib.Task.fst(1490,4-1490,27): Tm_ST
; @Pulse.Lib.Task.fst(1490,4-1490,27): Tm_Return
; @Pulse.Lib.Task.fst(1489,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1489,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1489,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1489,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): check_bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): Tm_Bind
; @Pulse.Lib.Task.fst(1488,4-1490,28): check_assert
; @Pulse.Lib.Task.fst(1488,4-1490,28): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1486,4-1486,18): check_if
; @Pulse.Lib.Task.fst(1485,2-1491,3): Tm_If
; @Pulse.Lib.Task.fst(1485,2-1491,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.spawn_workers] (...)’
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
       (HasType @x0 Pulse.Lib.Task.pool)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Prims.pos)
       (HasType @x3 (Tm_arrow_b4dbb7d4a4949931eff386aa84f07250 @x2))
       (HasType @x4 (Tm_refine_a286682057dc8da3c5e00381c6f12054 @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
      (and
       ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
       (or
        label_1
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (> (BoxInt_proj_0 (Prims.op_Subtraction @x2 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
       (or
        label_2
        ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
        (Valid
         ;; def=Pulse.Lib.Task.fst(1483,12-1483,13); use=Pulse.Lib.Task.fst(1483,12-1483,13)
         (Prims.precedes U_zero U_zero Prims.pos Prims.pos (Prims.op_Subtraction @x2 (BoxInt 1)) @x2)))))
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

; QUERY ID: (Pulse.Lib.Task.spawn_workers, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
  :named @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))

; Encoding query formula : forall (n: Prims.pos)
;   (runnable: Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t))
;   (__: Prims.squash (Pulse.Lib.Task.list_preorder [] [])).
;   Pulse.Lib.Task.list_anchor [] []
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1501,19-1501,73): st
; @Pulse.Lib.Task.fst(1501,19-1501,73): Tm_ST
; @Pulse.Lib.Task.fst(1500,54-1517,3): check_bind
; @Pulse.Lib.Task.fst(1500,54-1517,3): Tm_Bind
; @Pulse.Lib.Task.fst(1500,54-1517,3): check_tot_bind
; @Pulse.Lib.Task.fst(1500,54-1517,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1500,2-1500,53): check_assert
; @Pulse.Lib.Task.fst(1500,2-1500,53): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1498,1-1517,3): check_bind
; @Pulse.Lib.Task.fst(1498,1-1517,3): Tm_Bind
; @Pulse.Lib.Task.fst(1498,1-1517,3): check_tot_bind
; @Pulse.Lib.Task.fst(1498,1-1517,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1498,1-1517,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.setup_pool] (...)’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType
        @x2
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_preorder@tok U_zero) Pulse.Lib.Task.task_t)
           (Prims.Nil U_zero Pulse.Lib.Task.task_t))
          (Prims.Nil U_zero Pulse.Lib.Task.task_t)))))
      ;; def=Pulse.Lib.Task.fst(214,4-1501,41); use=Pulse.Lib.Task.fst(1501,22-1501,73)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(214,4-1501,41); use=Pulse.Lib.Task.fst(1501,22-1501,73)
       (Valid
        ;; def=Pulse.Lib.Task.fst(214,4-1501,41); use=Pulse.Lib.Task.fst(1501,22-1501,73)
        (ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.Lib.Task.list_anchor@tok U_zero) Pulse.Lib.Task.task_t)
          (Prims.Nil U_zero Pulse.Lib.Task.task_t))
         (Prims.Nil U_zero Pulse.Lib.Task.task_t)))))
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

; QUERY ID: (Pulse.Lib.Task.setup_pool, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
  :named @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
; Encoding query formula : forall (n: Prims.pos)
;   (runnable: Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t))
;   (__: Prims.squash (Pulse.Lib.Task.list_preorder [] []))
;   (g_runnable:
;   Pulse.Lib.AnchoredReference.ref (Prims.list Pulse.Lib.Task.task_t)
;     Pulse.Lib.Task.list_preorder
;     Pulse.Lib.Task.list_anchor).
;   Pulse.Lib.Core.emp == Pulse.Lib.Task.all_state_pred []
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.setup_pool] (...)’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType
        @x2
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_preorder@tok U_zero) Pulse.Lib.Task.task_t)
           (Prims.Nil U_zero Pulse.Lib.Task.task_t))
          (Prims.Nil U_zero Pulse.Lib.Task.task_t))))
       (HasType
        @x3
        (Pulse.Lib.AnchoredReference.ref
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t))))
      ;; def=Pulse.Lib.Task.fst(1502,10-1502,36); use=Pulse.Lib.Task.fst(1502,10-1502,36)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(1502,10-1502,36); use=Pulse.Lib.Task.fst(1502,10-1502,36)
       (=
        (Pulse.Lib.Core.emp Dummy_value)
        (Pulse.Lib.Task.all_state_pred (Prims.Nil U_zero Pulse.Lib.Task.task_t)))))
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

; QUERY ID: (Pulse.Lib.Task.setup_pool, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
  :named @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
(declare-fun Tm_refine_3d9284320f25eb7feb9207c59bad22c8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named refinement_kinding_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
      (= @x2 (Pulse.Lib.Task.Mkpool_st @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named refinement_interpretation_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
; haseq for Tm_refine_3d9284320f25eb7feb9207c59bad22c8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named haseqTm_refine_3d9284320f25eb7feb9207c59bad22c8))
; Encoding query formula : forall (n: Prims.pos)
;   (runnable: Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t))
;   (__: Prims.squash (Pulse.Lib.Task.list_preorder [] []))
;   (g_runnable:
;   Pulse.Lib.AnchoredReference.ref (Prims.list Pulse.Lib.Task.task_t)
;     Pulse.Lib.Task.list_preorder
;     Pulse.Lib.Task.list_anchor)
;   (__: Prims.unit)
;   (lk: Pulse.Lib.SpinLock.lock)
;   (p: Pulse.Lib.Task.pool_st)
;   (__: Prims.squash (p == Pulse.Lib.Task.Mkpool_st runnable g_runnable lk)).
;   lk ==
;   (match p as proj_ret returns$ Pulse.Lib.SpinLock.lock with
;     | { runnable = _ ; g_runnable = _ ; lk = lk } -> lk)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.setup_pool] (...)’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType
        @x2
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_preorder@tok U_zero) Pulse.Lib.Task.task_t)
           (Prims.Nil U_zero Pulse.Lib.Task.task_t))
          (Prims.Nil U_zero Pulse.Lib.Task.task_t))))
       (HasType
        @x3
        (Pulse.Lib.AnchoredReference.ref
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)))
       (HasType @x4 Prims.unit)
       (HasType @x5 Pulse.Lib.SpinLock.lock)
       (HasType @x6 Pulse.Lib.Task.pool_st)
       (HasType @x7 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x6 @x1 @x3 @x5)))
      ;; def=Pulse.Lib.Task.fst(248,2-1507,17); use=Pulse.Lib.Task.fst(248,2-1507,17)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(248,2-1507,17); use=Pulse.Lib.Task.fst(248,2-1507,17)
       (= @x5 (let ((@lb8 @x6)) (Pulse.Lib.Task.Mkpool_st_@lk @lb8)))))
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

; QUERY ID: (Pulse.Lib.Task.setup_pool, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
  :named @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
(declare-fun Tm_refine_3d9284320f25eb7feb9207c59bad22c8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named refinement_kinding_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
      (= @x2 (Pulse.Lib.Task.Mkpool_st @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named refinement_interpretation_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
; haseq for Tm_refine_3d9284320f25eb7feb9207c59bad22c8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named haseqTm_refine_3d9284320f25eb7feb9207c59bad22c8))
; Encoding query formula : forall (n: Prims.pos)
;   (runnable: Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t))
;   (__: Prims.squash (Pulse.Lib.Task.list_preorder [] []))
;   (g_runnable:
;   Pulse.Lib.AnchoredReference.ref (Prims.list Pulse.Lib.Task.task_t)
;     Pulse.Lib.Task.list_preorder
;     Pulse.Lib.Task.list_anchor)
;   (__: Prims.unit)
;   (lk: Pulse.Lib.SpinLock.lock)
;   (p: Pulse.Lib.Task.pool_st)
;   (__: Prims.squash (p == Pulse.Lib.Task.Mkpool_st runnable g_runnable lk)).
;   g_runnable ==
;   (match
;       p
;         as proj_ret
;           returns$
;             Pulse.Lib.AnchoredReference.ref (Prims.list Pulse.Lib.Task.task_t)
;               Pulse.Lib.Task.list_preorder
;               Pulse.Lib.Task.list_anchor
;     with
;     | { runnable = _ ; g_runnable = g_runnable ; lk = _ } -> g_runnable)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.setup_pool] (...)’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType
        @x2
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_preorder@tok U_zero) Pulse.Lib.Task.task_t)
           (Prims.Nil U_zero Pulse.Lib.Task.task_t))
          (Prims.Nil U_zero Pulse.Lib.Task.task_t))))
       (HasType
        @x3
        (Pulse.Lib.AnchoredReference.ref
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)))
       (HasType @x4 Prims.unit)
       (HasType @x5 Pulse.Lib.SpinLock.lock)
       (HasType @x6 Pulse.Lib.Task.pool_st)
       (HasType @x7 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x6 @x1 @x3 @x5)))
      ;; def=Pulse.Lib.Task.fst(246,2-1508,25); use=Pulse.Lib.Task.fst(246,2-1508,25)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(246,2-1508,25); use=Pulse.Lib.Task.fst(246,2-1508,25)
       (= @x3 (let ((@lb8 @x6)) (Pulse.Lib.Task.Mkpool_st_@g_runnable @lb8)))))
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

; QUERY ID: (Pulse.Lib.Task.setup_pool, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
  :named @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
(declare-fun Tm_refine_3d9284320f25eb7feb9207c59bad22c8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named refinement_kinding_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
      (= @x2 (Pulse.Lib.Task.Mkpool_st @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named refinement_interpretation_Tm_refine_3d9284320f25eb7feb9207c59bad22c8))
; haseq for Tm_refine_3d9284320f25eb7feb9207c59bad22c8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(244,5-1505,35); use=Pulse.Lib.Task.fst(1505,11-1505,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3d9284320f25eb7feb9207c59bad22c8))
  :named haseqTm_refine_3d9284320f25eb7feb9207c59bad22c8))
; Encoding query formula : forall (n: Prims.pos)
;   (runnable: Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t))
;   (__: Prims.squash (Pulse.Lib.Task.list_preorder [] []))
;   (g_runnable:
;   Pulse.Lib.AnchoredReference.ref (Prims.list Pulse.Lib.Task.task_t)
;     Pulse.Lib.Task.list_preorder
;     Pulse.Lib.Task.list_anchor)
;   (__: Prims.unit)
;   (lk: Pulse.Lib.SpinLock.lock)
;   (p: Pulse.Lib.Task.pool_st)
;   (__: Prims.squash (p == Pulse.Lib.Task.Mkpool_st runnable g_runnable lk)).
;   runnable ==
;   (match p as proj_ret returns$ Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t) with
;     | { runnable = runnable ; g_runnable = _ ; lk = _ } -> runnable)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.setup_pool] (...)’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t)))
       (HasType
        @x2
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Lib.Task.list_preorder@tok U_zero) Pulse.Lib.Task.task_t)
           (Prims.Nil U_zero Pulse.Lib.Task.task_t))
          (Prims.Nil U_zero Pulse.Lib.Task.task_t))))
       (HasType
        @x3
        (Pulse.Lib.AnchoredReference.ref
         (Prims.list U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_preorder U_zero Pulse.Lib.Task.task_t)
         (Pulse.Lib.Task.list_anchor U_zero Pulse.Lib.Task.task_t)))
       (HasType @x4 Prims.unit)
       (HasType @x5 Pulse.Lib.SpinLock.lock)
       (HasType @x6 Pulse.Lib.Task.pool_st)
       (HasType @x7 (Tm_refine_3d9284320f25eb7feb9207c59bad22c8 @x6 @x1 @x3 @x5)))
      ;; def=Pulse.Lib.Task.fst(245,2-1509,23); use=Pulse.Lib.Task.fst(245,2-1509,23)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(245,2-1509,23); use=Pulse.Lib.Task.fst(245,2-1509,23)
       (= @x1 (let ((@lb8 @x6)) (Pulse.Lib.Task.Mkpool_st_@runnable @lb8)))))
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

; QUERY ID: (Pulse.Lib.Task.setup_pool, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Task.list_preorder @u0 @x1) (ApplyTT (Pulse.Lib.Task.list_preorder@tok @u0) @x1))
    :pattern ((Pulse.Lib.Task.list_preorder @u0 @x1))
    :qid @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
  :named @kick_partial_app_aee4c2885ee2725ba95ee04a371208d3))
; Encoding query formula : forall (n: Prims.pos) (runnable: Pulse.Lib.Box.box (Prims.list Pulse.Lib.Task.task_t)).
;   Pulse.Lib.Task.list_preorder [] []
; Context: While encoding a query
; @Pulse.Lib.Task.fst(1500,2-1500,53): check_assert
; @Pulse.Lib.Task.fst(1500,2-1500,53): Tm_ProofHintWithBinders
; @Pulse.Lib.Task.fst(1498,1-1517,3): check_bind
; @Pulse.Lib.Task.fst(1498,1-1517,3): Tm_Bind
; @Pulse.Lib.Task.fst(1498,1-1517,3): check_tot_bind
; @Pulse.Lib.Task.fst(1498,1-1517,3): Tm_TotBind
; @Pulse.Lib.Task.fst(1498,1-1517,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Task.setup_pool] (...)’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Pulse.Lib.Box.box (Prims.list U_zero Pulse.Lib.Task.task_t))))
      ;; def=Pulse.Lib.Task.fst(104,5-210,17); use=Pulse.Lib.Task.fst(1500,16-1500,43)
      (or
       label_1
       ;; def=Pulse.Lib.Task.fst(104,5-210,17); use=Pulse.Lib.Task.fst(1500,16-1500,43)
       (Valid
        ;; def=Pulse.Lib.Task.fst(104,5-210,17); use=Pulse.Lib.Task.fst(1500,16-1500,43)
        (ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.Lib.Task.list_preorder@tok U_zero) Pulse.Lib.Task.task_t)
          (Prims.Nil U_zero Pulse.Lib.Task.task_t))
         (Prims.Nil U_zero Pulse.Lib.Task.task_t)))))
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

; QUERY ID: (Pulse.Lib.Task.setup_pool, 6)
; STATUS: unsat
